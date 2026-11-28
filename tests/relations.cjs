const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {execFileSync} = require('node:child_process');
const {setImmediate} = require('node:timers');
const root = path.join(__dirname, '..');
const source = fs.readFileSync(path.join(root, 'worker.js'), 'utf8');
let forcedClock = false, ticks = 0;
const scope = {};
vm.runInNewContext(source.replace('  workerScope.onmessage = async function (e) {',
  '  workerScope.audit = {collectTaxonomyFast, collectTaxonomyFactors, isProbablePrime, reset: () => {workStarts = new Map(); incompleteReasons = new Set();}, notes: () => [...incompleteReasons]};\n  workerScope.onmessage = async function (e) {') + '\n__compendiumWorkerMain(scope);', {
  scope, performance: {now: () => performance.now() + (forcedClock ? ++ticks*1000 : 0)},
  setTimeout: (fn, ms) => ms === 0 ? setImmediate(fn) : setTimeout(fn, ms), clearTimeout
});
const browser = { window: {} };
vm.createContext(browser);
vm.runInContext(fs.readFileSync(path.join(root, 'taxonomy/data.js'), 'utf8'), browser);
browser.window.INTEGER_TAXONOMY_DATA = browser.INTEGER_TAXONOMY_DATA;
vm.runInContext(fs.readFileSync(path.join(root, 'taxonomy/relations.js'), 'utf8'), browser);
const project = browser.window.IntegerRelations.project;
const direct = (state = 'true', confidence = 'proven', facts = {}) => ({state, confidence, facts, formula: 'test', evidence: 'test'});
function assert(value, message) { if (!value) throw Error(message); }
async function run() {
  const fixtures = JSON.parse(execFileSync('python', [path.join(__dirname, 'taxonomy-fixtures.py')], {encoding: 'utf8', maxBuffer: 2*1024*1024}));
  let checks = 0;
  for (const f of fixtures) {
    scope.audit.reset();
    const n = BigInt(f.n);
    const fast = await scope.audit.collectTaxonomyFast(n, f.expected.prime, () => {});
    const factors = f.factors.map(p => ({...p, p: BigInt(p.pStr)}));
    const results = {...fast, ...scope.audit.collectTaxonomyFactors(n, factors)};
    for (const [id, expected] of Object.entries(f.expected)) {
      const definition = browser.window.IntegerRelations.schema.properties.find(p => p.id === id);
      if (f.n < Number(definition.domain.slice(1))) continue;
      assert(results[id]?.state === String(expected), `${f.n} ${id}: ${results[id]?.state} != ${expected}`);
      assert(results[id].confidence === 'proven', 'Small values must be proven');
      checks++;
    }
    const view = project({}, results, String(n));
    assert(view.conflicts.length === 0, `Unexpected conflict for ${n}: ${view.conflicts}`);
    assert(new Set(view.all.map(p => p.propertyId)).size === view.all.length, 'Duplicate IDs');
    for (const owner of view.representatives) for (const ancestor of owner.ancestors) {
      assert(ancestor.inclusionPaths.length > 0, 'Ancestor has no explanation path');
      for (const route of ancestor.inclusionPaths) {
        assert(route[0].id === owner.propertyId && route.at(-1).id === ancestor.propertyId, 'Path belongs to another representative');
        for (let i = 1; i < route.length; i++) assert(browser.window.IntegerRelations.schema.unconditional_implications.some(e => e.from_id === route[i-1].id && e.to_id === route[i].id), 'Path contains an unproven or conditional edge');
      }
    }
    checks += 2;
  }
  let view = project({}, {prime: direct()}, '13');
  assert(view.representatives.length === 1 && view.representatives[0].propertyId === 'prime', 'Only prime should represent its parents');
  assert(view.all.filter(p => p.propertyId === 'squarefree').length === 1, 'Diamond ancestor counted twice');
  const squarefreePaths = view.representatives[0].ancestors.find(p => p.propertyId === 'squarefree').inclusionPaths;
  assert(squarefreePaths.some(p => p.map(s => s.id).join('/') === 'prime/squarefree') && squarefreePaths.some(p => p.map(s => s.id).join('/') === 'prime/cyclic_order/squarefree'), 'Alternative inclusion paths lost');
  assert(view.representatives[0].ancestors.some(p => p.propertyId === 'unitary_deficient'), 'Transitive ancestor missing');
  view = project({}, {prime: direct('unknown'), prime_power: direct()}, '13');
  assert(view.representatives.some(p => p.propertyId === 'prime_power'), 'Unknown child folded parent');
  view = project({}, {prime: direct('true', 'probable'), prime_power: direct()}, '13');
  assert(view.representatives.some(p => p.propertyId === 'prime_power'), 'Probable child folded parent');
  assert(!view.results.cyclic_order, 'Probable prime propagated');
  view = project({}, {semiprime: direct(), composite: direct('false')}, '4');
  assert(view.conflicts.length > 0 && view.representatives.some(p => p.propertyId === 'semiprime'), 'Contradiction lost');
  view = project({}, {hyperperfect: direct('true', 'proven', {'hyperperfect.k': 2})}, '21');
  assert(view.results.deficient?.state === 'true', 'Conditional rule did not fire');
  assert(view.representatives.some(p => p.propertyId === 'deficient'), 'Conditional relation folded a property');
  view = project({}, {hyperperfect: direct('true', 'proven', {'hyperperfect.k': '1'})}, '6');
  assert(view.results.perfect?.state === 'true', 'Exact decimal parameter comparison failed');
  view = project({}, {binary_balanced: direct()}, '9');
  assert(!view.results.even, 'Category inferred evenness');
  view = project({}, {powerful: direct(), squarefree: direct()}, '1');
  assert(!view.conflicts.length, '1 boundary rejected');
  view = project({fundamental: [{name: '짝수', term: 'parity'}]}, {}, '-2');
  assert(view.all.some(p => p.name === '짝수'), 'Integer-mode parity lost');
  for (const n of [0n, 6210001000n]) {
    scope.audit.reset();
    const results = await scope.audit.collectTaxonomyFast(n, false, () => {});
    assert(n === 0n ? results.three_squares.state === 'true' && results.two_squares.state === 'true' : results.autobiographical.state === 'true', `Boundary ${n}`);
  }
  scope.audit.reset(); forcedClock = true;
  const limited = await scope.audit.collectTaxonomyFast(12345n, false, () => {});
  forcedClock = false;
  assert(limited.central_binomial.state === 'unknown' && limited.partition_number.state === 'unknown', 'Timeout interpreted as false');
  assert(scope.audit.notes().length >= 2, 'Unknown reasons missing');
  const probable = scope.audit.collectTaxonomyFactors((1n << 127n)-1n, [{p: (1n << 127n)-1n, pStr: ((1n << 127n)-1n).toString(), exp: 1}]);
  assert(probable.prime.confidence === 'probable', 'Large primality presented as proof');
  let jobId = 0;
  for (const n of ['13', '21', '1210', '1568', '0', '-1']) {
    const messages = [], combined = {};
    scope.postMessage = message => {
      messages.push(message);
      Object.assign(combined, message.data?.relationResults || {});
    };
    await scope.onmessage({data: {jobId: ++jobId, rawInput: n}});
    assert(messages[0].stage === 'basic' && messages.at(-1).stage === 'deep', `Worker protocol failed for ${n}`);
    assert(messages.every(m => m.stage !== 'error'), `Worker error for ${n}`);
    const expected = fixtures.find(f => String(f.n) === n)?.expected;
    if (expected) for (const id of browser.window.IntegerRelations.schema.requested_property_ids) {
      assert(combined[id]?.state === String(expected[id]), `Worker omitted ${n} ${id}`);
    }
    if (n === '0') assert(combined.three_squares.state === 'true', 'Zero result lost in worker messages');
    if (n === '-1') assert(!messages.at(-1).data.extraAlgebraic.some(p => p.term === 'sum_of_squares'), 'Negative square sum regression');
  }
  const registry = JSON.parse(fs.readFileSync(path.join(root, 'taxonomy/structure.json'), 'utf8'));
  assert(JSON.stringify(registry) === JSON.stringify(browser.window.IntegerRelations.schema), 'Generated registry is stale');
  console.log(JSON.stringify({passed: true, samples: fixtures.length, propertyChecks: checks, inferenceAndBoundaryChecks: 19, fullWorkerCases: 6}, null, 2));
}
run();
