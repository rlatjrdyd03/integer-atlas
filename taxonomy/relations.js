/* Pure presentation/inference layer. Categories never imply membership. */
(function (root) {
  'use strict';
  const schema = root.INTEGER_TAXONOMY_DATA;
  const definitions = new Map(schema.properties.map(p => [p.id, p]));
  const basicProperties = new Set(schema.presentation.basic_property_ids || []);
  const displayEdges = schema.unconditional_implications.filter(edge => edge.display_relation === 'special_case');
  const aliases = {
    '소수': 'prime', '합성수': 'composite', '반소수': 'semiprime',
    '강력한 수': 'powerful', '제곱 인자 없는 수': 'squarefree',
    '부족수': 'deficient', '완전수': 'perfect', '과잉수': 'abundant',
    '유니타리 완전수': 'unitary_perfect', '절약수': 'frugal',
    '짝수': 'even', '두 제곱수의 합인 수': 'two_squares'
  };
  const fallbackCategories = { fundamental: 'fundamental', primeTraits: 'prime_classes', divisorProps: 'divisor_structure', algebraic: 'algebraic', digits: 'decimal_digits' };
  const categoryLabels = { fundamental: '기본 분류', algebraic: '거듭제곱·기타 수열', ...Object.fromEntries(schema.categories.map(c => [c.id, c.label])) };
  function fmtShort(n, maxLen = 18) {
    const s = n.toString();
    if (s.length <= maxLen) return s.replace(/\B(?=(\d{3})+(?!\d))/g, ',');
    return `${s.slice(0, 6)}…${s.slice(-4)}`;
  }
  function definingFormula(property, n) {
    const value = fmtShort(n);
    if (property.term === 'practical') return `∀m ∈ {1,…,${value}}, ∃D ⊆ Div(${value}) : m = Σ_{d∈D} d`;
    if (property.term === 'primitive_root_modulus') return `∃g : ord_${value}(g) = φ(${value}), gcd(g,${value}) = 1`;
    if (property.term === 'constructible_polygon') return `정${value}각형은 자와 컴퍼스로 작도 가능`;
    if (property.term === 'full_reptend') return `period_10(1/${value}) = ${fmtShort(n - 1n)}`;
    return property.formula;
  }
  function inferredFormula(id, n) {
    const value = fmtShort(n);
    const forms={
      prime_power:`${value} = p^e  (∃p ∈ ℙ, e ∈ ℤ_{≥1})`,
      composite_prime_power:`${value} = p^e  (∃p ∈ ℙ, e ∈ ℤ_{≥2})`,
      perfect_power:`${value} = a^e  (∃a,e ∈ ℤ_{≥2})`,
      two_squares:`${value} = a^2 + b^2  (∃a,b ∈ ℤ_{≥0})`,
      three_squares:`${value} = a^2 + b^2 + c^2  (∃a,b,c ∈ ℤ_{≥0})`,
      cyclic_order:`∀G : |G| = ${value} ⇒ G ≅ ℤ/${value}ℤ`,
      deficient:`s(${value}) < ${value}`,
      perfect:`s(${value}) = ${value}`,
      abundant:`s(${value}) > ${value}`,
      unitary_deficient:`s*(${value}) < ${value}`,
      unitary_perfect:`s*(${value}) = ${value}`,
      unitary_abundant:`s*(${value}) > ${value}`
    };
    return forms[id] || definitions.get(id).definition;
  }
  function test(c, facts) {
    if (c.facts) {
      if (!c.facts.every(k => facts[k] !== undefined)) return false;
      return c.op === 'equal' ? facts[c.facts[0]] === facts[c.facts[1]] : facts[c.facts[0]] !== facts[c.facts[1]];
    }
    if (facts[c.fact] === undefined) return false;
    const exact = value => typeof value === 'string' && /^\d+$/.test(value) ? BigInt(value) : typeof value === 'number' && Number.isSafeInteger(value) ? BigInt(value) : value;
    const a = exact(facts[c.fact]), b = exact(c.value);
    return c.op === 'eq' ? a === b : a >= b;
  }
  function project(groups, direct = {}, nStr = '0') {
    const n = BigInt(nStr), nodes = new Map(), results = {}, legacyEvidence = new Map();
    const conflicts = [];
    for (const [group, items] of Object.entries(groups)) {
      for (const p of items || []) {
        const id = p.propertyId || aliases[p.name] || p.id;
        // Registry definitions apply only in their declared domain.
        const inDomain = !definitions.has(id) || n >= BigInt(definitions.get(id).domain.slice(1));
        // Preserve integer-mode legacy properties such as negative even numbers.
        if (!inDomain && p.name !== '짝수') continue;
        if (definitions.has(id) && direct[id]) { legacyEvidence.set(id, p.formula); continue; }
        const key = definitions.has(id) && inDomain ? id : `legacy:${p.name}`;
        nodes.set(key, { ...p, formula: p.displayFormula || definingFormula(p, n), explanation: p.displayExplanation, propertyId: key, category: fallbackCategories[group], confidence: p.confidence || 'proven', evidence: p.evidence || p.formula, ancestors: [] });
      }
    }
    for (const [id, value] of Object.entries(direct)) {
      if (!definitions.has(id)) continue;
      results[id] = { ...value };
      if (value.state !== 'true') continue;
      const def = definitions.get(id);
      nodes.set(id, { propertyId: id, name: def.label, term: id, formula: value.displayFormula || (id === 'two_squares' && legacyEvidence.get(id)) || value.formula || def.definition, explanation: value.displayExplanation, category: basicProperties.has(id) ? 'fundamental' : def.category, confidence: value.confidence, evidence: value.evidence, facts: value.facts, ancestors: [] });
    }
    const trueProven = id => results[id]?.state === 'true' && results[id]?.confidence === 'proven';
    let changed = true;
    const proofs = new Map();
    while (changed) {
      changed = false;
      const apply = (id, premises, note, conditional, displayRelation) => {
        if (results[id]?.state === 'false' && results[id]?.confidence === 'proven') {
          const message = `${definitions.get(id).label}: 직접 판정과 관계 추론이 충돌했습니다.`;
          if (!conflicts.includes(message)) conflicts.push(message);
          return;
        }
        if (!proofs.has(id)) proofs.set(id, []);
        const evidence = { premises, note, conditional, displayRelation };
        if (!proofs.get(id).some(p => JSON.stringify(p) === JSON.stringify(evidence))) proofs.get(id).push(evidence);
        if (trueProven(id)) return;
        // Probable false is not a proven contradiction; retain its evidence.
        results[id] = { state: 'true', confidence: 'proven', evidence: note, source: 'derived', previous: results[id] };
        const def = definitions.get(id);
        nodes.set(id, { propertyId: id, name: def.label, term: id, category: basicProperties.has(id) ? 'fundamental' : def.category, formula: inferredFormula(id,n), confidence: 'proven', evidence: note, conditional, ancestors: [] });
        changed = true;
      };
      for (const edge of schema.unconditional_implications) {
        if (trueProven(edge.from_id)) apply(edge.to_id, [edge.from_id], edge.proof_note, false, edge.display_relation);
      }
      for (const rule of schema.conditional_rules) {
        if (!rule.if_all.every(trueProven)) continue;
        const facts = Object.assign({}, ...rule.if_all.map(id => results[id].facts || {}));
        if (rule.when.every(c => test(c, facts))) for (const id of rule.then_all) apply(id, rule.if_all, rule.proof_note, true, rule.display_relation);
      }
    }
    for (const group of [...schema.exact_one_groups, ...schema.disjoint_pairs]) {
      if (n >= BigInt(group.domain.slice(1)) && group.members.filter(trueProven).length > 1) conflicts.push(`${group.members.map(id => definitions.get(id).label).join(' / ')}: 배타 관계가 충돌했습니다.`);
    }
    const ancestors = id => {
      const found = new Set();
      const walk = child => {
        for (const e of displayEdges) if (e.from_id === child && trueProven(e.to_id) && !found.has(e.to_id)) { found.add(e.to_id); walk(e.to_id); }
      };
      walk(id);
      return found;
    };
    const hidden = new Set();
    if (!conflicts.length) for (const node of nodes.values()) {
      if (!trueProven(node.propertyId)) continue;
      for (const id of ancestors(node.propertyId)) if (!basicProperties.has(id)) hidden.add(id);
    }
    const all = [...nodes.values()];
    const representatives = all.filter(p => !hidden.has(p.propertyId));
    for (const p of representatives) {
      if (!trueProven(p.propertyId)) continue;
      // Keep paths local to this representative: a shared ancestor can have
      // different explanations under different child properties.
      const paths = new Map();
      const walkPaths = path => {
        const child = path[path.length - 1];
        for (const edge of displayEdges) {
          if (edge.from_id !== child || !trueProven(edge.to_id) || path.includes(edge.to_id)) continue;
          const next = [...path, edge.to_id];
          if (!paths.has(edge.to_id)) paths.set(edge.to_id, []);
          paths.get(edge.to_id).push(next.map(id => ({ id, name: definitions.get(id).label })));
          walkPaths(next);
        }
      };
      walkPaths([p.propertyId]);
      p.ancestors = [...ancestors(p.propertyId)].filter(id => nodes.has(id) && !basicProperties.has(id)).map(id => ({ ...nodes.get(id), inclusionPaths: paths.get(id) || [] }));
    }
    for (const p of all) p.proofs = proofs.get(p.propertyId) || [];
    return { all, representatives, results, conflicts, categoryLabels, confirmedCount: all.filter(p => p.confidence === 'proven').length, probableCount: all.filter(p => p.confidence !== 'proven').length };
  }
  root.IntegerRelations = { project, schema };
  const notes = {
    prime_power: '소수 자체도 지수 1인 소수 거듭제곱수입니다. 1은 제외합니다.',
    hyperperfect: 'k=1은 완전수이고 k≥2이면 부족수입니다. 1은 제외합니다.',
    cyclic_order: '위수가 n인 모든 군이 순환군이라는 뜻입니다. 십진 순환수나 법 원시근을 갖는 수와 구별합니다. 1도 포함합니다.',
    equidigital: '1은 분해 표기를 1로 보고 숫자 개수를 1로 셉니다. 절약수·등자릿수·낭비수 중 정확히 하나가 성립합니다.',
    central_binomial: 'j=0일 때 1, j=1일 때 2입니다. j≥2일 때만 합성수입니다.',
    partition_number: 'p(0)=p(1)=1입니다. 분할의 순서는 구별하지 않습니다.',
    three_squares: '여기서 제곱의 밑은 0을 허용합니다. n에서 4의 인수를 모두 제거한 결과가 7 mod 8이면 표현할 수 없습니다.',
    autobiographical: '0부터 위치를 셉니다. 선행 0 없이 최대 10자리이며, 표시되지 않은 숫자는 등장 횟수가 0이어야 합니다.'
  };
  if (root.MATH_GLOSSARY) for (const p of schema.properties) {
    if (!root.MATH_GLOSSARY[p.id]) root.MATH_GLOSSARY[p.id] = { title: p.label, symbol: '', def: p.definition, note: notes[p.id] || '정의역: ' + ({ N0: '0 이상의 정수', N1: '양의 정수', N2: '2 이상의 정수' }[p.domain]) + '. 포함 관계는 정의와 정리로 확인된 경우에만 적용합니다.' };
  }
})(typeof window !== 'undefined' ? window : globalThis);
