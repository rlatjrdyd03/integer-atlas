/* Local, reversible localization. Mathematical IDs and worker data stay unchanged. */
(function () {
  'use strict';
  const supported = ['ko', 'en', 'ja'];
  const catalog = window.INTEGER_LOCALES;
  const phrases = new Map(Object.entries(catalog.phrases));
  for (const [id, source] of Object.entries(window.MATH_GLOSSARY)) {
    const entry = catalog.glossary[id];
    if (!entry) throw Error(`Missing glossary translation: ${id}`);
    const title = {en: entry.en.title, ja: entry.ja.title};
    if (!phrases.has(source.title)) phrases.set(source.title, title);
    const short = source.title.split('(')[0].trim();
    if (!phrases.has(short)) phrases.set(short, title);
  }
  for (const property of window.INTEGER_TAXONOMY_DATA.properties) {
    const entry = catalog.glossary[property.id];
    phrases.set(property.definition, {en: entry.en.def, ja: entry.ja.def});
    if (!phrases.has(property.label)) phrases.set(property.label, {en: entry.en.title, ja: entry.ja.title});
  }
  const keys = [...phrases.keys()].sort((a,b) => b.length-a.length);
  const pattern = new RegExp(keys.map(k => k.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('|'), 'g');
  let locale = 'ko';
  try {
    const desired = new URLSearchParams(location.search).get('lang') || localStorage.getItem('integer-atlas-language');
    if (supported.includes(desired)) locale = desired;
  } catch (_) { /* Storage restrictions do not prevent language switching. */ }
  function text(source) {
    const value = String(source ?? '');
    if (locale === 'ko') return value;
    if (!/[가-힣]/.test(value)) return value;
    const trimmed = value.trim();
    if (phrases.has(trimmed)) return value.replace(trimmed, phrases.get(trimmed)[locale]);
    return value
      .replace(/현재 '양의 정수\(ℕ\) 모드'에서는 1 이상의 자연수만 다룹니다\. .+의 성질을 보려면 '모든 정수\(ℤ\) 모드'로 전환하십시오\./g, () => locale === 'en' ? 'Positive-integer mode accepts n≥1. Switch to all integers (ℤ) to inspect zero or negative integers.' : '正の整数モードはn≥1のみを扱います。0や負数の性質を見るには、すべての整数（ℤ）に切り替えてください。')
      .replace(/정(\d+)각형은 자와 컴퍼스로 작도 가능/g, (_,n) => locale === 'en' ? `Regular ${n}-gon is constructible with straightedge and compass` : `正${n}角形は定規とコンパスで作図可能`)
      .replace(/정(\d+)각형 작도 가능/g, (_,n) => locale === 'en' ? `Regular ${n}-gon is constructible` : `正${n}角形が作図可能`)
      .replace(/앞 k자리 수/g, () => locale === 'en' ? 'first k digits' : '先頭k桁の数')
      .replace(/현재 (\d+)개 발견/g, (_,n) => locale === 'en' ? `${n} found` : `${n}件を確認`)
      .replace(/완전 (\d+)제곱수/g, (_,n) => locale === 'en' ? `Perfect ${n}-th power` : `${n}乗数`)
      .replace(/(\d+)의 거듭제곱수/g, (_,n) => locale === 'en' ? `Power of ${n}` : `${n}の冪`)
      .replace(/(\d+)진 회문수/g, (_,n) => locale === 'en' ? `Base-${n} palindrome` : `${n}進回文数`)
      .replace(/(\d+)-배수완전수/g, (_,n) => locale === 'en' ? `${n}-multiperfect number` : `${n}倍積完全数`)
      .replace(/(\d+)개/g, (_,n) => locale === 'en' ? `${n} items` : `${n}件`)
      .replace(/(\d+)자리/g, (_,n) => locale === 'en' ? `${n} digits` : `${n}桁`)
      .replace(pattern, match => phrases.get(match)[locale]);
  }
  function glossary(id) {
    const source = window.MATH_GLOSSARY[id];
    if (!source || locale === 'ko') return source;
    const symbol = text(source.symbol);
    return { ...catalog.glossary[id][locale], symbol: /[가-힣]/.test(symbol) ? '' : symbol };
  }
  const originals = new WeakMap();
  const attrs = new WeakMap();
  const attributeNames = ['placeholder', 'title', 'aria-label'];
  function translateNode(node) {
    if (node.nodeType === Node.TEXT_NODE) {
      if (node.parentElement?.closest('script, style, [data-no-i18n]')) return;
      let record = originals.get(node);
      if (!record || node.data !== record.output) record = {source: node.data};
      const output = text(record.source);
      originals.set(node, {...record, output});
      if (node.data !== output) node.data = output;
      return;
    }
    if (node.nodeType !== Node.ELEMENT_NODE || node.matches('script,style,[data-no-i18n]')) return;
    const record = attrs.get(node) || {};
    for (const name of attributeNames) {
      if (!node.hasAttribute(name)) continue;
      const current = node.getAttribute(name);
      let original = record[name];
      if (!original || current !== original.output) original = {source: current};
      const output = text(original.source);
      record[name] = {...original, output};
      if (current !== output) node.setAttribute(name, output);
    }
    attrs.set(node, record);
    for (const child of node.childNodes) translateNode(child);
  }
  function readingVisibility() {
    const reading = document.getElementById('displayReading');
    const digits = document.getElementById('displayNumber').textContent.replace(/[^0-9]/g, '');
    reading.hidden = locale !== 'ko' || !(digits === '0' || digits.length >= 5);
  }
  let pending = new Set(), queued = false;
  const observer = new MutationObserver(records => {
    for (const record of records) {
      if (record.type === 'characterData') pending.add(record.target);
      else if (record.type === 'attributes') pending.add(record.target);
      else for (const node of record.addedNodes) pending.add(node);
    }
    if (!queued && pending.size) {
      queued = true;
      queueMicrotask(() => {
        queued = false;
        const nodes = pending; pending = new Set();
        for (const node of nodes) if (node.isConnected) translateNode(node);
        readingVisibility();
      });
    }
  });
  const select = document.getElementById('languageSelect');
  function setLocale(next) {
    if (!supported.includes(next)) return;
    locale = next;
    try {localStorage.setItem('integer-atlas-language', locale);} catch (_) {}
    document.documentElement.lang = locale;
    document.title = {ko:'정수록',en:'Integer Atlas',ja:'整数アトラス'}[locale];
    select.value = locale;
    translateNode(document.body);
    readingVisibility();
    document.dispatchEvent(new CustomEvent('integeratlas:languagechange', {detail: {locale}}));
  }
  window.I18n = {text, glossary, setLocale, get locale() {return locale;}, localize: () => translateNode(document.body)};
  select.addEventListener('change', () => {
    setLocale(select.value);
    try {
      const url = new URL(location.href);
      url.searchParams.set('lang', locale);
      history.replaceState(null, '', url);
    } catch (_) {}
  });
  observer.observe(document.body, {childList:true,subtree:true,characterData:true,attributes:true,attributeFilter:attributeNames});
  setLocale(locale);
})();
