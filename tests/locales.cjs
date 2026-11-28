const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {setImmediate} = require('node:timers');
const {URLSearchParams} = require('node:url');
const root = path.join(__dirname, '..');
const read = file => fs.readFileSync(path.join(root, file), 'utf8');
function assert(value, message) {if (!value) throw Error(message);}
const browser = {window:{}, location:{search:''}, localStorage:{getItem:()=>null}, URLSearchParams};
vm.createContext(browser);
vm.runInContext(read('glossary.js'), browser);
vm.runInContext(read('taxonomy/data.js'), browser);
browser.window.INTEGER_TAXONOMY_DATA = browser.INTEGER_TAXONOMY_DATA;
vm.runInContext(read('taxonomy/relations.js'), browser);
vm.runInContext(read('locales/catalog.js'), browser);
const source = read('locales/i18n.js');
// Exercise the same translation core without a DOM; browser checks cover the adapter.
vm.runInContext(source.slice(0, source.indexOf('  const originals')) + 'window.I18n={text,glossary,setLocale:next=>locale=next};})();', browser);
const {I18n, MATH_GLOSSARY, INTEGER_LOCALES} = browser.window;
const scope = {}, strings = new Set();
function collect(value, key) {
  if (key === 'koreanReading') return; // Korean number readings are hidden in other locales.
  if (typeof value === 'string' && /[가-힣]/.test(value)) strings.add(value);
  else if (Array.isArray(value)) value.forEach(v => collect(v));
  else if (value && typeof value === 'object') Object.entries(value).forEach(([k,v]) => collect(v,k));
}
scope.postMessage = message => collect(message);
vm.runInNewContext(read('worker.js')+'\n__compendiumWorkerMain(scope);', {
  scope, performance, setTimeout:(fn,ms)=>ms===0?setImmediate(fn):setTimeout(fn,ms), clearTimeout
});
async function run() {
  for (let n=-10;n<=1000;n++) await scope.onmessage({data:{jobId:n+11,rawInput:String(n)}});
  let checks=0;
  for (const locale of ['en','ja']) {
    I18n.setLocale(locale);
    for (const id of Object.keys(MATH_GLOSSARY)) {
      const translated = I18n.glossary(id);
      assert(translated && ['title','def','note'].every(k=>translated[k] && !/[가-힣]/.test(translated[k])), `Incomplete ${locale} glossary: ${id}`);
      checks++;
    }
    for (const [ko, values] of Object.entries(INTEGER_LOCALES.phrases)) {
      assert(!/[가-힣]/.test(values[locale]), `Untranslated catalog value: ${ko}`);
    }
    for (const value of strings) {
      assert(!/[가-힣]/.test(I18n.text(value)), `Untranslated ${locale} worker output: ${value}`);
      checks++;
    }
    const math='σ(12) = 28; 2^64 + 1; 0.1; gcd(n,φ(n)) = 1';
    assert(I18n.text(math)===math,'Mathematical expression was changed');
  }
  I18n.setLocale('ko');
  for (const value of strings) assert(I18n.text(value)===value,'Korean source did not round trip');
  assert(Object.keys(MATH_GLOSSARY).length===118,'Unexpected glossary coverage');
  console.log(JSON.stringify({passed:true,glossaryEntries:118,locales:['en','ja'],workerRange:'-10..1000',localizedChecks:checks},null,2));
}
run();
