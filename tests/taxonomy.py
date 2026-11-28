"""Finite regression checks; mathematical proof notes remain authoritative."""
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
data = json.loads((ROOT / 'taxonomy/structure.json').read_text(encoding='utf-8'))
props = {p['id']: p for p in data['properties']}
assert len(props) == len(data['properties'])
assert len(set(data['requested_property_ids'])) == 19
assert set(data['requested_property_ids']) <= props.keys()
categories = {c['id'] for c in data['categories']}
assert all(p['category'] in categories for p in props.values())
edges = data['unconditional_implications']
graph = {p: [] for p in props}
for e in edges:
    a, b = e['from_id'], e['to_id']
    assert a in props and b in props and e['proof_note']
    # Domains describe accepted inputs, not the smallest true member.
    graph[a].append(b)

def visit(p, path):
    assert p not in path, ('cycle', path, p)
    for q in graph[p]:
        visit(q, path + [p])

for p in props:
    visit(p, [])

LIMIT = 2000
central = {math.comb(2*j, j): j for j in range(30)}
part = [1] + [0]*100
for k in range(1, 101):
    for j in range(k, 101):
        part[j] += part[j-k]

def factors(n):
    out = []
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out

def prime(n):
    return n >= 2 and all(n % p for p in range(2, math.isqrt(n)+1))

def square(n):
    return n >= 0 and math.isqrt(n)**2 == n

def classify(n):
    f = factors(n)
    omega = sum(e for p, e in f)
    sigma = math.prod((p**(e+1)-1)//(p-1) for p, e in f)
    unitary = math.prod(1+p**e for p, e in f)
    phi = n
    for p, e in f:
        phi = phi//p*(p-1)
    cost = sum(len(str(p)) + (len(str(e)) if e > 1 else 0) for p, e in f) if n > 1 else 1
    digits = str(n)
    expanded = [p for p, e in f for _ in range(e)]
    isprime = omega == 1
    prev, nxt = n-1, n+1
    if isprime and n > 2:
        while not prime(prev): prev -= 1
        while not prime(nxt): nxt += 1
    residual = n-1
    if residual > 0:
        for p in (2, 3):
            while residual % p == 0: residual //= p
    denominator = sigma-n-1
    k = (n-1)//denominator if denominator > 0 and (n-1) % denominator == 0 else 0
    two = any(square(n-a*a) for a in range(math.isqrt(n)+1))
    reduced = n
    while reduced and reduced % 4 == 0: reduced //= 4
    binary = bin(n)[2:]
    r = {
        'prime': isprime, 'composite': n > 1 and not isprime,
        'semiprime': omega == 2, 'prime_power': len(f) == 1,
        'composite_prime_power': len(f) == 1 and omega >= 2,
        'powerful': all(e >= 2 for p, e in f),
        'perfect_power': bool(f) and math.gcd(*(e for p, e in f)) >= 2,
        'squarefree': all(e == 1 for p, e in f),
        'deficient': sigma < 2*n, 'perfect': sigma == 2*n, 'abundant': sigma > 2*n,
        'unitary_deficient': unitary < 2*n, 'unitary_perfect': unitary == 2*n,
        'unitary_abundant': unitary > 2*n,
        'frugal': cost < len(digits), 'equidigital': cost == len(digits),
        'extravagant': cost > len(digits), 'even': n % 2 == 0,
        'unusual': bool(f) and f[-1][0]**2 > n,
        'brilliant': omega == 2 and len(str(expanded[0])) == len(str(expanded[1])),
        'cyclic_order': math.gcd(n, phi) == 1, 'hyperperfect': k >= 1,
        'weak_prime': isprime and n > 2 and 2*n < prev+nxt,
        'pierpont_prime': isprime and residual == 1,
        'two_squares': two, 'three_squares': reduced % 8 != 7,
        'loeschian': any(a*a+a*b+b*b == n for a in range(math.isqrt(n)+1) for b in range(math.isqrt(n)+1)),
        'hypotenuse': any(square(n*n-a*a) for a in range(1, n)),
        'central_binomial': n in central, 'partition_number': n in part,
        'rhonda': n > 1 and math.prod(map(int, digits)) == 10*sum(expanded),
        'binary_balanced': binary.count('0') == binary.count('1'),
        'autobiographical': len(digits) <= 10 and all(digits.count(str(i)) == (int(digits[i]) if i < len(digits) else 0) for i in range(10)),
    }
    facts = {'hyperperfect.k': k, 'prime_power.e': omega,
             'brilliant.p': expanded[0] if expanded else None,
             'brilliant.q': expanded[1] if len(expanded) > 1 else None,
             'central_binomial.index': central.get(n)}
    assert set(r) == set(props)
    return r, facts

def condition(c, facts):
    op = c['op']
    if op in ('equal', 'different'):
        a, b = (facts[x] for x in c['facts'])
        return (a == b) if op == 'equal' else (a != b)
    a = facts[c['fact']]
    return a is not None and (a == c['value'] if op == 'eq' else a >= c['value'])

checks = 0
for n in range(1, LIMIT+1):
    r, facts = classify(n)
    for e in edges:
        assert not r[e['from_id']] or r[e['to_id']], (n, e)
        assert not r[e['from_id']] or n >= int(props[e['to_id']]['domain'][1])
        checks += 1
    for rule in data['conditional_rules']:
        assert set(rule['if_all'] + rule['then_all']) <= props.keys()
        assert rule['requires_confidence'] == 'proven' and not rule['fold_parent']
        if all(r[x] for x in rule['if_all']) and all(condition(c, facts) for c in rule['when']):
            assert all(r[x] for x in rule['then_all']), (n, rule)
        checks += 1
    for group in data['exact_one_groups']:
        if n >= int(group['domain'][1]):
            assert sum(r[x] for x in group['members']) == 1, (n, group)
            checks += 1
    for group in data['disjoint_pairs']:
        if n >= int(group['domain'][1]):
            assert not all(r[x] for x in group['members']), (n, group)
            checks += 1

for e in data['forbidden_implications_with_counterexamples']:
    r, _ = classify(int(e['n']))
    assert r[e['from_id']] and not r[e['not_implies']], e
    checks += 1

print(f'PASS: {len(props)} properties, 19 requested, {len(edges)} edges, 8 conditional rules; {checks} finite checks (n=1..{LIMIT}).')
