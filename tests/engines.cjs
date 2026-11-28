const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {setImmediate} = require('node:timers');
const source = fs.readFileSync(path.join(__dirname, '../worker.js'), 'utf8');
const scope = {};
vm.runInNewContext(source.replace('  workerScope.onmessage = async function (e) {',
  '  workerScope.audit = {factorizeContinuous, hasTotientSolution, getLuckyMap, isProbablePrime}; currentJobId = 1;\n  workerScope.onmessage = async function (e) {') + '\n__compendiumWorkerMain(scope);', {
  scope, performance, clearTimeout, setTimeout: (fn, ms) => ms === 0 ? setImmediate(fn) : setTimeout(fn, ms)
});
async function run() {
  const inputs = [1000003n * 1000033n, 499979n * 1000000007n, 3n * ((1n << 127n) - 1n), 99991n ** 2n, 2n ** 100n * 5n ** 20n];
  for (const n of inputs) {
    const factors = await scope.audit.factorizeContinuous(n, false, 1, () => {});
    if (factors.reduce((v, f) => v * f.p ** BigInt(f.exp), 1n) !== n) throw Error('factor product mismatch');
    if (!factors.every(f => scope.audit.isProbablePrime(f.p))) throw Error('nonprime factor');
  }
  // phi(m) >= sqrt(m/2): for target <=200, m<=80000 is exhaustive.
  const limit = 80000, phi = Int32Array.from({length: limit + 1}, (_, i) => i);
  for (let p = 2; p <= limit; p++) if (phi[p] === p) for (let m = p; m <= limit; m += p) phi[m] -= phi[m] / p;
  const images = new Set(phi.slice(1));
  for (let n = 1; n <= 200; n++) {
    const divisors = [];
    for (let d = 1; d <= n; d++) if (n % d === 0) divisors.push(BigInt(d));
    if (scope.audit.hasTotientSolution(BigInt(n), divisors) !== images.has(n)) throw Error('inverse totient mismatch: ' + n);
  }
  let reference = Array.from({length: 50000}, (_, i) => 2 * i + 1), index = 1;
  while (index < reference.length && reference[index] <= reference.length) {
    const step = reference[index];
    reference = reference.filter((_, i) => (i + 1) % step !== 0);
    index++;
  }
  const actual = [...scope.audit.getLuckyMap().keys()];
  if (actual.length !== reference.length || actual.some((v, i) => v !== reference[i])) throw Error('lucky sieve mismatch');
  return {passed: true, factorCases: inputs.length, inverseTotientTargets: 200, luckyTerms: actual.length};
}
run().then(result => console.log(JSON.stringify(result, null, 2))).catch(error => { console.error(error); process.exitCode = 1; });
