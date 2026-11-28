const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {setImmediate} = require('node:timers');
const source = fs.readFileSync(path.join(__dirname, '../worker.js'), 'utf8');
const scope = {};
const instrumented = source.replace('  workerScope.onmessage = async function (e) {',
  '  workerScope.audit = {findLeylandPair, powCapped, collectDeepProperties};\n  workerScope.onmessage = async function (e) {');
vm.runInNewContext(instrumented + '\n__compendiumWorkerMain(scope);', {
  scope, performance, clearTimeout,
  setTimeout: (fn, ms) => ms === 0 ? setImmediate(fn) : setTimeout(fn, ms)
});
async function run() {
  let generated = 0;
  for (let x = 2n; x <= 40n; x++) for (let y = 2n; y <= x; y++) {
    const n = x ** y + y ** x;
    const pair = await scope.audit.findLeylandPair(n);
    if (!pair || pair.x ** pair.y + pair.y ** pair.x !== n) throw Error(`Leyland: ${x}, ${y}`);
    generated++;
  }
  for (let base = 0n; base <= 12n; base++) for (let exp = 0n; exp <= 12n; exp++) for (let cap = 0n; cap <= 30n; cap++) {
    const exact = base ** exp;
    const want = exact > cap ? cap + 1n : exact;
    if (scope.audit.powCapped(base, exp, cap) !== want) throw Error('Capped power mismatch');
  }
  const n = 3n ** 2047n;
  const deep = await scope.audit.collectDeepProperties(n, [{p: 3n, pStr: '3', exp: 2047}], false);
  if (!deep.divisorProps.some(p => p.name === '산술수')) throw Error('Large arithmetic input skipped');
  if (!deep.divisorProps.some(p => p.name === '부족수')) throw Error('Large divisor-sum input skipped');
  return {passed: true, generatedLeylandCases: generated, cappedPowerCases: 13 * 13 * 31, largeArithmeticDigits: String(n).length};
}
run().then(result => console.log(JSON.stringify(result, null, 2))).catch(error => {
  console.error(error);
  process.exitCode = 1;
});
