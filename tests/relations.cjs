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
  '  workerScope.audit = {collectTaxonomyFast, collectTaxonomyFactors, displayWitness, isProbablePrime, reset: () => {workStarts = new Map(); incompleteReasons = new Set();}, notes: () => [...incompleteReasons]};\n  workerScope.onmessage = async function (e) {') + '\n__compendiumWorkerMain(scope);', {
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
    for (const id of ['unitary_deficient','unitary_perfect','unitary_abundant']) {
      const result=results[id];
      assert(result.displayFormula.startsWith('s*(') && result.displayExplanation, 'Unitary notation/explanation missing');
      if(result.displayDivisors) {
        const divisors=result.displayDivisors.map(BigInt);
        const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
        assert(divisors.every(d=>d>0n && d<n && n%d===0n && gcd(d,n/d)===1n), 'Invalid unitary proper divisor');
        const reference=[];
        for(let d=1n;d<n;d++)if(n%d===0n&&gcd(d,n/d)===1n)reference.push(d.toString());
        assert(reference.join(',')===result.displayDivisors.join(','), 'Unitary divisor explanation is incomplete');
      }
    }
    for (const [id, result] of Object.entries(results)) {
      if (!result.displayWitness) continue;
      assert(result.state === 'true' && result.displayFormula, 'Witness attached to a non-true result');
      const w=result.displayWitness.map(BigInt);
      if (id==='two_squares' || id==='three_squares') assert(w.reduce((s,v)=>s+v*v,0n)===n && w.every(v=>v>=0n), `Invalid square witness for ${n}`);
      if (id==='loeschian') assert(w[0]**2n+w[0]*w[1]+w[1]**2n===n && w.every(v=>v>=0n), `Invalid norm witness for ${n}`);
      if (id==='hypotenuse') assert(w[0]>0n && w[1]>0n && w[0]**2n+w[1]**2n===n*n && w[2]===n, `Invalid triangle witness for ${n}`);
      if (id==='perfect_power') assert(w[0]**w[1]===n && w[0]>=2n && w[1]>=2n, `Invalid power witness for ${n}`);
      assert(result.evidence===result.formula,'Verification evidence was overwritten');
    }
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
        for (let i = 1; i < route.length; i++) assert(browser.window.IntegerRelations.schema.unconditional_implications.some(e => e.from_id === route[i-1].id && e.to_id === route[i].id && e.display_relation === 'special_case'), 'Path contains an edge outside the definitional allowlist');
      }
    }
    checks += 2;
  }
  let view = project({}, {prime: direct()}, '13');
  const primeNode = view.representatives.find(p => p.propertyId === 'prime');
  assert(primeNode && primeNode.ancestors.length === 1 && primeNode.ancestors[0].propertyId === 'prime_power', 'Prime should fold only its definitional parent');
  assert(view.all.filter(p => p.propertyId === 'squarefree').length === 1, 'Diamond ancestor counted twice');
  for (const id of ['deficient', 'unitary_deficient', 'equidigital', 'unusual', 'cyclic_order', 'squarefree']) assert(view.representatives.some(p => p.propertyId === id), `Distant property ${id} should remain independent`);
  assert(view.results.deficient.state === 'true', 'Internal validation inference was removed');
  view = project({}, {weak_prime: direct()}, '3797');
  const weakNode = view.representatives.find(p => p.propertyId === 'weak_prime');
  assert(weakNode.ancestors.map(p => p.propertyId).join('/') === 'prime_power', 'Basic prime should not be duplicated in ancestor list');
  assert(view.representatives.some(p => p.propertyId === 'prime' && p.category === 'fundamental'), 'Basic prime must remain visible');
  assert(weakNode.ancestors.find(p => p.propertyId === 'prime_power').inclusionPaths[0].map(p => p.id).join('/') === 'weak_prime/prime/prime_power', 'Definitional transitive path missing');
  view = project({}, {brilliant: direct()}, '21');
  assert(view.representatives.some(p => p.propertyId === 'composite' && p.category === 'fundamental'), 'Basic composite must remain visible');
  assert(!view.representatives.find(p => p.propertyId === 'brilliant').ancestors.some(p => p.propertyId === 'composite'), 'Basic composite duplicated in ancestor list');
  view = project({}, {semiprime: direct()}, '15');
  assert(view.representatives.find(p => p.propertyId === 'semiprime').ancestors.length === 0, 'Empty ancestor list must stay empty after excluding basic properties');
  view = project({}, {perfect: direct()}, '6');
  assert(view.representatives.find(p => p.propertyId === 'perfect').ancestors.some(p => p.propertyId === 'hyperperfect'), 'Perfect/Hyperperfect special case lost');
  view = project({}, {deficient: direct()}, '13');
  assert(view.representatives.find(p => p.propertyId === 'deficient').ancestors.length === 0 && view.representatives.some(p => p.propertyId === 'unitary_deficient'), 'Divisor-sum inequality still folds results');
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
  scope.audit.reset(); forcedClock=true;
  const presentationTimeout=await scope.audit.collectTaxonomyFast(123456789123456789n,false,()=>{});
  forcedClock=false;
  assert(presentationTimeout.three_squares.state==='true' && !presentationTimeout.three_squares.displayWitness && presentationTimeout.three_squares.displayFormula.includes('a^2 + b^2 + c^2'), 'Presentation timeout changed the verdict or invented a witness');
  const displayView=project({}, {three_squares:{...direct(),formula:'verification algorithm',evidence:'kept evidence',displayFormula:'13 = 0^2 + 2^2 + 3^2'}}, '13');
  assert(displayView.all[0].formula==='13 = 0^2 + 2^2 + 3^2' && displayView.all[0].evidence==='kept evidence','Display and evidence were not separated');
  const sixty=scope.audit.collectTaxonomyFactors(60n,[{p:2n,pStr:'2',exp:2},{p:3n,pStr:'3',exp:1},{p:5n,pStr:'5',exp:1}]);
  assert(sixty.unitary_perfect.displayFormula==='s*(60) = 1 + 3 + 4 + 5 + 12 + 15 + 20 = 60','Unitary perfect number should show its actual proper-divisor sum');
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
