const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {setImmediate} = require('node:timers');
const scope = {};
let forcedClock = false, tick = 0;
const clock = {now: () => performance.now() + (forcedClock ? ++tick * 3000 : 0)};
const source = fs.readFileSync(path.join(__dirname, '../worker.js'), 'utf8');
vm.runInNewContext(source.replace('  workerScope.onmessage = async function (e) {',
  '  workerScope.audit={collectFastProperties,getLuckyMap,getUlamMap,findDivisorSubset,hasTotientSolution};\n  workerScope.onmessage = async function (e) {') + '\n__compendiumWorkerMain(scope);', {
  scope, performance: clock, clearTimeout, setTimeout: (fn, ms) => ms === 0 ? setImmediate(fn) : setTimeout(fn, ms)
});
async function hasFast(n, name) {
  const found = {};
  try {
    const result = await scope.audit.collectFastProperties(n, result => {
      if (Object.values(result.groups).flat().some(p => p.name === name)) throw found;
    });
    return Object.values(result.groups).flat().some(p => p.name === name);
  } catch (error) { if (error === found) return true; throw error; }
}
async function run() {
  let factorial = 1n;
  for (let k = 2n; k <= 301n; k++) factorial *= k;
  if (!await hasFast(factorial, '계승수 (팩토리얼 수)')) throw Error('301! skipped');
  const repunit = (10n ** 2500n - 1n) / 9n;
  if (!await hasFast(repunit * repunit, '뎀로 수')) throw Error('4999-digit Demlo skipped');
  let a = 5n, base = 10n;
  for (let k = 1; k <= 2100; k++) {
    const carry = ((a * a - a) / base) % 10n;
    a += ((10n - carry) * 9n % 10n) * base;
    base *= 10n;
  }
  if (a.toString().length <= 2000 || !await hasFast(a, '자기동형수')) throw Error('large automorphic input skipped');
  if (!await hasFast(100001n, '묵시록 거듭제곱수')) throw Error('exponent 100001 skipped');
  const lucky = scope.audit.getLuckyMap(100100);
  if (!lucky || ![...lucky.keys()].some(n => n > 100000)) throw Error('lucky range not expanded');
  const ulam = scope.audit.getUlamMap(26000);
  if (!ulam || ![...ulam.keys()].some(n => n > 25000)) throw Error('Ulam range not expanded');
  const absent = await scope.audit.findDivisorSubset([2n, 4n, 6n], 7n);
  if (absent.chosen || !absent.exhausted) throw Error('subset absence');
  const present = await scope.audit.findDivisorSubset([1n, 2n, 3n, 4n], 6n);
  if (!present.chosen || present.chosen.reduce((sum, d) => sum + d, 0n) !== 6n) throw Error('subset witness');
  forcedClock = true;
  const interrupted = await scope.audit.findDivisorSubset([2n, 4n, 6n], 7n);
  if (interrupted.exhausted || interrupted.chosen) throw Error('timeout treated as absence');
  if (scope.audit.hasTotientSolution(14n, [1n, 2n, 7n, 14n]) !== null) throw Error('inverse timeout treated as absence');
  forcedClock = false;
  return {passed: true, factorialDigits: factorial.toString().length, demloDigits: 4999, automorphicDigits: a.toString().length, exponent: 100001, luckyMax: Math.max(...lucky.keys()), ulamMax: Math.max(...ulam.keys())};
}
run().then(result => console.log(JSON.stringify(result, null, 2))).catch(error => {console.error(error);process.exitCode=1;});
