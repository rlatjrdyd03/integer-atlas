// Web Worker: 임의 정밀도 정수(BigInt) 순수 성질 + 수식 도출 근거 + 연속 비동기 소인수분해 엔진

function __compendiumWorkerMain(workerScope) {
  let currentJobId = 0;
  let incompleteReasons = new Set();
  let workStarts = new Map();
  const WORK_MEMORY_BYTES = 32n * 1024n * 1024n;
  function allowWork(name, milliseconds = 500) {
    const now = performance.now();
    if (!workStarts.has(name)) workStarts.set(name, now);
    if (now - workStarts.get(name) <= milliseconds) return true;
    noteIncomplete(`${name}: 계산 시간 예산에 도달해 미판정`);
    return false;
  }
  function allowMemory(name, bytes) {
    if (bytes <= WORK_MEMORY_BYTES) return true;
    noteIncomplete(`${name}: 예상 작업 메모리가 32MiB를 넘어 미판정`);
    return false;
  }
  const primeMemo = new Map();
  const factorMemo = new Map();
  let trialPrimes = null;
  function getTrialPrimes() {
    if (trialPrimes) return trialPrimes;
    const limit = 20000, composite = new Uint8Array(limit + 1);
    const primes = [];
    for (let p = 2; p <= limit; p++) {
      if (composite[p]) continue;
      if (p >= 5) primes.push(BigInt(p));
      for (let m = p * p; m <= limit; m += p) composite[m] = 1;
    }
    trialPrimes = primes;
    return primes;
  }
  function remember(map, key, value, maxSize) {
    if (map.has(key)) map.delete(key);
    map.set(key, value);
    if (map.size > maxSize) map.delete(map.keys().next().value);
    return value;
  }
  // 루카스–레머 (메르센 수 2^q - 1) & 페핀 (페르마 수 2^(2^k) + 1) 확정 소수 증명
  const provenPrimeMemo = new Map();
  function isProvenPrimeBySpecialTest(p) {
    if (p < (1n << 64n)) return true;
    const key = p.toString();
    if (provenPrimeMemo.has(key)) return provenPrimeMemo.get(key);
    let ok = false;
    // 1) Lucas-Lehmer test for Mersenne number p = 2^q - 1 (q prime, q <= 20000)
    if (p > 3n && ((p + 1n) & p) === 0n) {
      const q = (p + 1n).toString(2).length - 1;
      if (q >= 3 && q <= 20000 && isProbablePrime(BigInt(q))) {
        let s = 4n;
        for (let i = 0; i < q - 2; i++) {
          s = (s * s - 2n) % p;
          if (s < 0n) s += p;
        }
        ok = (s === 0n);
      }
    }
    // 2) Pépin's test for Fermat number F_k = 2^(2^k) + 1 (2^k <= 16384)
    if (!ok && p > 3n && ((p - 1n) & (p - 2n)) === 0n) {
      const e = (p - 1n).toString(2).length - 1;
      if (e >= 2 && e <= 16384 && (e & (e - 1)) === 0) {
        ok = modPow(3n, (p - 1n) >> 1n, p) === p - 1n;
      }
    }
    return remember(provenPrimeMemo, key, ok, 64);
  }

  function noteIncomplete(reason) { incompleteReasons.add(reason); }
  function collectCoverageNotes(n) {
    const a = absBig(n);
    if (n <= 0n) return;
    if (a >= 2n ** 64n && !isProvenPrimeBySpecialTest(a)) {
      noteIncomplete("큰 수의 소수성은 확률적 검사이며 확정 증명은 아닙니다.");
    }
  }

  // MessageChannel yields to messages without the background-tab timer delay.
  const yieldQueue = [];
  const yieldChannel = typeof MessageChannel !== "undefined" ? new MessageChannel() : null;
  if (yieldChannel) yieldChannel.port1.onmessage = () => { const resolve = yieldQueue.shift(); if (resolve) resolve(); };
  function yieldSlice() {
    if (!yieldChannel) return new Promise(resolve => setTimeout(resolve, 0));
    return new Promise(resolve => { yieldQueue.push(resolve); yieldChannel.port2.postMessage(null); });
  }

  function absBig(n) {
    return n < 0n ? -n : n;
  }

  function gcd(a, b) {
    a = absBig(a);
    b = absBig(b);
    while (b !== 0n) {
      const t = a % b;
      a = b;
      b = t;
    }
    return a;
  }

  function lcmBig(a, b) {
    if (a === 0n || b === 0n) return 0n;
    return absBig((a / gcd(a, b)) * b);
  }

  function modPow(base, exp, mod) {
    if (mod === 1n) return 0n;
    let result = 1n;
    base = ((base % mod) + mod) % mod;
    while (exp > 0n) {
      if ((exp & 1n) === 1n) result = (result * base) % mod;
      exp >>= 1n;
      base = (base * base) % mod;
    }
    return result;
  }

  function isqrt(n) {
    if (n < 0n) throw new Error("Negative sqrt");
    if (n < 2n) return n;
    const bitLen = BigInt(n.toString(2).length);
    let x = 1n << ((bitLen + 1n) >> 1n);
    while (true) {
      const y = (x + n / x) >> 1n;
      if (y >= x) return x;
      x = y;
    }
  }

  function iroot(n, k) {
    if (n === 0n || n === 1n) return { root: n, exact: true };
    const kBig = BigInt(k);
    const bitLen = n.toString(2).length;
    const approxBits = Math.max(1, Math.ceil(bitLen / k));
    let x = 1n << BigInt(approxBits);
    const kMinus1 = kBig - 1n;
    while (true) {
      const xPow = x ** kMinus1;
      const y = (kMinus1 * x + n / xPow) / kBig;
      if (y >= x) {
        while ((x + 1n) ** kBig <= n) x += 1n;
        while (x ** kBig > n) x -= 1n;
        return { root: x, exact: x ** kBig === n };
      }
      x = y;
    }
  }

  const SMALL_PRIMES = [
    2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n, 41n, 43n, 47n,
    53n, 59n, 61n, 67n, 71n, 73n, 79n, 83n, 89n, 97n
  ];

  // 고도합성수·초과잉수: 기본 캐시를 재사용하고 큰 입력은 예산 내에서 확장
  function buildExtremalDivisorMaps(LIMIT) {
    workStarts.delete("고도합성·초과잉수 탐색");
    const cands = [];
    const primes = [2n, 3n, ...getTrialPrimes()];
    let aborted = false;
    function dfs(pIdx, maxExp, curVal, curDivs, curSigma) {
      if (aborted) return;
      if ((cands.length & 255) === 0 && (!allowWork("고도합성·초과잉수 탐색", 2000) || !allowMemory("극값 수 후보", BigInt(cands.length + 256) * BigInt(LIMIT.toString().length * 3 + 128)))) { aborted = true; return; }
      cands.push({ val: curVal, divs: curDivs, sigma: curSigma });
      if (pIdx >= primes.length) return;
      const p = primes[pIdx];
      let nextVal = curVal;
      let pPowSum = 1n;
      let pPow = 1n;
      for (let e = 1; e <= maxExp; e++) {
        nextVal *= p;
        if (nextVal > LIMIT) break;
        pPow *= p;
        pPowSum += pPow;
        dfs(pIdx + 1, e, nextVal, curDivs * BigInt(e + 1), curSigma * pPowSum);
        if (aborted) return;
      }
    }
    dfs(0, LIMIT.toString(2).length - 1, 1n, 1n, 1n);
    if (aborted) return null;
    cands.sort((a, b) => (a.val < b.val ? -1 : a.val > b.val ? 1 : 0));

    const hcMap = new Map();
    const saMap = new Map();
    let maxDivs = 0n;
    let bestSaVal = 1n;
    let bestSaSigma = 0n;

    for (const c of cands) {
      if (c.divs > maxDivs) {
        hcMap.set(c.val.toString(), { divs: c.divs, prevMax: maxDivs });
        maxDivs = c.divs;
      }
      // c.sigma / c.val > bestSaSigma / bestSaVal  <=>  c.sigma * bestSaVal > bestSaSigma * c.val
      if (c.sigma * bestSaVal > bestSaSigma * c.val) {
        saMap.set(c.val.toString(), { sigma: c.sigma });
        bestSaVal = c.val;
        bestSaSigma = c.sigma;
      }
    }
    return { HIGHLY_COMPOSITE_MAP: hcMap, SUPERABUNDANT_MAP: saMap };
  }
  let extremalLimit = 10n ** 18n;
  let extremalMaps = buildExtremalDivisorMaps(extremalLimit);
  function getExtremalMaps(n, factors) {
    if (n <= extremalLimit && extremalMaps) return extremalMaps;
    const primes = [2n, 3n, ...getTrialPrimes()];
    const canonical = factors.every((f, i) => f.p === primes[i] && (i === 0 || f.exp <= factors[i - 1].exp));
    if (canonical) {
      const expanded = buildExtremalDivisorMaps(n);
      if (expanded) { extremalMaps = expanded; extremalLimit = n; return expanded; }
    }
    return { HIGHLY_COMPOSITE_MAP: new Map(), SUPERABUNDANT_MAP: new Map() };
  }

  // 작은 입력용 기본 캐시와 입력에 따른 동적 생성
  let UNTOUCHABLE_SET = null;
  function getUntouchableSet() {
    if (UNTOUCHABLE_SET) return UNTOUCHABLE_SET;
    const MAX_U = 5000;
    const SIEVE_M = 350000;
    const sArr = new Int32Array(SIEVE_M + 1);
    const half = SIEVE_M >> 1;
    for (let d = 1; d <= half; d++) {
      for (let m = d << 1; m <= SIEVE_M; m += d) {
        sArr[m] += d;
      }
    }
    const touchable = new Uint8Array(MAX_U + 1);
    for (let m = 2; m <= SIEVE_M; m++) {
      const sm = sArr[m];
      if (sm <= MAX_U) touchable[sm] = 1;
    }
    const primesU = [];
    for (let i = 2; i <= MAX_U; i++) {
      if (sArr[i] === 1) primesU.push(i);
    }
    for (let i = 0; i < primesU.length; i++) {
      const p = primesU[i];
      if (1 + p <= MAX_U) touchable[1 + p] = 1;
      for (let j = i + 1; j < primesU.length; j++) {
        const v = 1 + p + primesU[j];
        if (v <= MAX_U) touchable[v] = 1;
        else break;
      }
    }
    UNTOUCHABLE_SET = new Set();
    for (let n = 1; n <= MAX_U; n++) {
      if (!touchable[n]) UNTOUCHABLE_SET.add(n);
    }
    return UNTOUCHABLE_SET;
  }

  async function isUntouchable(n) {
    if (n <= 5000n) return getUntouchableSet().has(Number(n));
    // A witness is enough to disprove untouchability, even for huge targets.
    if (isProbablePrime(n - 1n)) return false; // s((n-1)^2) = n
    if ((n & 1n) === 1n) {
      for (const p of [2n, 3n, ...getTrialPrimes()]) {
        if (!allowWork("불가촉수 증인 탐색", 2000)) return null;
        const q = n - 1n - p;
        if (q <= p) break;
        if (isProbablePrime(q)) return false; // s(pq) = 1+p+q
      }
    }
    // Any composite m with s(m)=n satisfies m <= (n-1)^2.
    const bound = (n - 1n) ** 2n;
    if (!allowMemory("불가촉수 전수 검사", (bound + 1n) * 4n)) return null;
    const limit = Number(bound), sums = new Uint32Array(limit + 1);
    for (let d = 1; d * 2 <= limit; d++) {
      if ((d & 127) === 0) {
        if (!allowWork("불가촉수 전수 검사", 2000)) return null;
        await yieldSlice();
      }
      for (let m = d * 2; m <= limit; m += d) sums[m] += d;
    }
    for (let m = 2; m <= limit; m++) if (BigInt(sums[m]) === n) return false;
    return true;
  }

  let LUCKY_MAP = null;
  let luckyLimit = 0;
  function getLuckyMap(target = 100000) {
    if (LUCKY_MAP && target <= luckyLimit) return LUCKY_MAP;
    if (!allowMemory("행운의 수 체", BigInt(target) * 64n)) return null;
    let arr = [];
    for (let x = 1; x <= target; x += 2) arr.push(x);
    let idx = 1;
    while (idx < arr.length && arr[idx] <= arr.length) {
      if (!allowWork("행운의 수 체", 2000)) return null;
      const step = arr[idx];
      let write = 0;
      for (let i = 0; i < arr.length; i++) {
        if ((i + 1) % step !== 0) arr[write++] = arr[i];
      }
      arr.length = write;
      idx++;
    }
    LUCKY_MAP = new Map();
    for (let i = 0; i < arr.length; i++) {
      LUCKY_MAP.set(arr[i], i + 1);
    }
    luckyLimit = target;
    return LUCKY_MAP;
  }

  let ULAM_MAP = null;
  let ulamLimit = 0;
  function getUlamMap(target = 25000) {
    if (ULAM_MAP && target <= ulamLimit) return ULAM_MAP;
    if (!allowMemory("울람 수 생성", BigInt(target) * 32n)) return null;
    const MAX_ULAM = target;
    const ways = new Uint8Array(MAX_ULAM + 1);
    const firstTerm = new Int32Array(MAX_ULAM + 1);
    const ulams = [1, 2];
    ways[3] = 1;
    firstTerm[3] = 1;
    const nextMap = new Map([[1, null], [2, null]]);
    for (let cand = 3; cand <= MAX_ULAM; cand++) {
      if ((cand & 255) === 0 && !allowWork("울람 수 생성", 2000)) return null;
      if (ways[cand] === 1) {
        nextMap.set(cand, [firstTerm[cand], cand - firstTerm[cand]]);
        for (let i = 0; i < ulams.length; i++) {
          const s = ulams[i] + cand;
          if (s <= MAX_ULAM) {
            if (ways[s] < 2) ways[s]++;
            if (ways[s] === 1) firstTerm[s] = ulams[i];
          }
        }
        ulams.push(cand);
      }
    }
    ULAM_MAP = nextMap;
    ulamLimit = target;
    return ULAM_MAP;
  }

  // 페르마 소수 여부 판정: p = 2^(2^k) + 1 이면서 소수
  function isFermatPrime(p) {
    if (p < 3n) return false;
    const m = p - 1n;
    if ((m & (m - 1n)) !== 0n) return false;
    const exp = m.toString(2).length - 1;
    return exp > 0 && (exp & (exp - 1)) === 0;
  }

  // 비토션트 짝수 판정: φ(m) = n 인 자연수 해 m 존재 여부 역추적 백트래킹
  function hasTotientSolution(n, allDivisors) {
    if (n === 1n) return true;
    if ((n & 1n) === 1n) return false;
    if (!allDivisors) return true; // 약수 목록 생략된 거대 수는 보수적으로 패스
    const candPrimes = [];
    for (const d of allDivisors) {
      if (!allowWork("역토션트 탐색", 2000)) return null;
      const pCand = d + 1n;
      if (isProbablePrime(pCand)) candPrimes.push(pCand);
    }
    candPrimes.sort((a, b) => (a > b ? -1 : a < b ? 1 : 0));

    const failedStates = new Set();
    const memoLimit = Math.min(50000, Number(WORK_MEMORY_BYTES / BigInt(n.toString().length * 8 + 512)));
    let exhausted = true;
    function dfs(idx, rem) {
      if (!allowWork("역토션트 탐색", 2000)) { exhausted = false; return false; }
      if (rem === 1n) return true;
      if ((rem & 1n) === 1n) return false;
      const state = `${idx}:${rem}`;
      if (failedStates.has(state)) return false;
      for (let i = idx; i < candPrimes.length; i++) {
        const p = candPrimes[i];
        const pm1 = p - 1n;
        if (rem % pm1 === 0n) {
          let r2 = rem / pm1;
          while (true) {
            if (dfs(i + 1, r2)) return true;
            if (r2 % p !== 0n) break;
            r2 /= p;
          }
        }
      }
      if (failedStates.size < memoLimit) failedStates.add(state);
      return false;
    }
    const found = dfs(0, n);
    return found ? true : exhausted ? false : null;
  }

  function isProbablePrime(n) {
    const key = n.toString();
    if (primeMemo.has(key)) return primeMemo.get(key);
    return remember(primeMemo, key, testProbablePrime(n), 512);
  }

  function testProbablePrime(n) {
    if (n < 2n) return false;
    for (const p of SMALL_PRIMES) {
      if (n === p) return true;
      if (n % p === 0n) return false;
    }
    let d = n - 1n;
    let s = 0;
    while ((d & 1n) === 0n) {
      d >>= 1n;
      s++;
    }
    const bases = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n, 41n, 43n, 47n, 53n];
    for (const a of bases) {
      if (n <= a) break;
      let x = modPow(a, d, n);
      if (x === 1n || x === n - 1n) continue;
      let composite = true;
      for (let r = 1; r < s; r++) {
        x = (x * x) % n;
        if (x === n - 1n) {
          composite = false;
          break;
        }
      }
      if (composite) return false;
    }
    return true;
  }

  function isPerfectSquare(n) {
    if (n < 0n) return false;
    const r = n & 15n;
    if (r !== 0n && r !== 1n && r !== 4n && r !== 9n) return false;
    const rt = isqrt(n);
    return rt * rt === n;
  }

  function sumDecimalDigitsStr(s) {
    let sum = 0n;
    for (let i = 0; i < s.length; i++) {
      const c = s.charCodeAt(i) - 48;
      if (c >= 0 && c <= 9) sum += BigInt(c);
    }
    return sum;
  }

  function formatKoreanReading(n) {
    if (n === 0n) return "영(零)";
    const isNeg = n < 0n;
    const s = absBig(n).toString();
    const units = ["", "만", "억", "조", "경", "해", "자", "양", "구", "간", "정", "재", "극", "항하사", "아승기", "나유타", "불가사의", "무량대수"];
    if (s.length > units.length * 4) {
      return `${isNeg ? "음(−) " : ""}10^${s.length - 1} 단위의 거대 정수 (${s.length}자리)`;
    }
    const chunks = [];
    for (let i = s.length; i > 0; i -= 4) {
      chunks.push(s.slice(Math.max(0, i - 4), i));
    }
    const parts = [];
    for (let i = chunks.length - 1; i >= 0; i--) {
      const val = parseInt(chunks[i], 10);
      if (val > 0) parts.push(`${val.toLocaleString("ko-KR")}${units[i]}`);
    }
    return (isNeg ? "음(−) " : "") + parts.join(" ");
  }

  // 수식 내부용 숫자 포맷터 (정식 수학 빼기 기호 − 및 쉼표 적용, 긴 수는 축약)
  function fmtBig(val, maxLen = 22) {
    const s = typeof val === "bigint" ? val.toString() : String(val);
    const isNeg = s.startsWith("-");
    const digs = isNeg ? s.slice(1) : s;
    if (/^\d+$/.test(digs)) {
      if (digs.length <= maxLen) {
        return (isNeg ? "−" : "") + digs.replace(/\B(?=(\d{3})+(?!\d))/g, ",");
      }
      return `${isNeg ? "−" : ""}${digs.slice(0, 9)}…${digs.slice(-5)}(${digs.length}자리)`;
    }
    return s;
  }

  function trimBigStr(s, maxLen = 24) {
    return fmtBig(s, maxLen);
  }

  function sortFactors(map) {
    return Array.from(map.entries())
      .map(([pStr, exp]) => ({ p: BigInt(pStr), pStr, exp }))
      .sort((a, b) => (a.p < b.p ? -1 : a.p > b.p ? 1 : 0));
  }

  // 내부 보조용 빠른 동기 인수분해
  function quickSyncFactorize(n, limitMs = 200) {
    if (n < 2n) return { complete: true, factors: [] };
    const key = n.toString();
    if (factorMemo.has(key)) return { complete: true, factors: factorMemo.get(key) };
    const result = quickFactorizeUncached(n, limitMs);
    if (result.complete) remember(factorMemo, key, result.factors, 64);
    return result;
  }

  function quickFactorizeUncached(n, limitMs) {
    const deadline = performance.now() + limitMs;
    const map = new Map();
    let rem = n;
    function add(p) {
      const k = p.toString();
      map.set(k, (map.get(k) || 0) + 1);
    }
    while ((rem & 1n) === 0n) { add(2n); rem >>= 1n; }
    while (rem % 3n === 0n) { add(3n); rem /= 3n; }
    for (const d of getTrialPrimes()) {
      if (d * d > rem) break;
      while (rem % d === 0n) { add(d); rem /= d; }
    }
    if (rem === 1n) return { complete: true, factors: sortFactors(map) };
    if (isProbablePrime(rem)) { add(rem); return { complete: true, factors: sortFactors(map) }; }

    const stack = [rem];
    while (stack.length > 0) {
      if (performance.now() > deadline) { noteIncomplete("보조 소인수분해 시간 제한으로 일부 성질 미판정"); return { complete: false, factors: [] }; }
      const cur = stack.pop();
      if (cur === 1n) continue;
      if (isProbablePrime(cur)) { add(cur); continue; }
      const sq = isqrt(cur);
      if (sq * sq === cur) { stack.push(sq, sq); continue; }
      let f = null;
      for (let c = 1n; c <= 16n && !f; c++) {
        let y = 2n, r = 1n, q = 1n, g = 1n, x = 2n, ys = 2n;
        const m = 128n;
        while (g === 1n) {
          if (performance.now() > deadline) break;
          x = y;
          for (let i = 0n; i < r; i++) y = (y * y + c) % cur;
          let k = 0n;
          while (k < r && g === 1n) {
            ys = y;
            const lim = m < r - k ? m : r - k;
            for (let i = 0n; i < lim; i++) {
              y = (y * y + c) % cur;
              q = (q * (x > y ? x - y : y - x)) % cur;
            }
            g = gcd(q, cur);
            k += m;
          }
          r <<= 1n;
        }
        if (g === cur) {
          do {
            if (performance.now() > deadline) break;
            ys = (ys * ys + c) % cur;
            g = gcd(x > ys ? x - ys : ys - x, cur);
          } while (g === 1n);
        }
        if (g > 1n && g < cur) f = g;
      }
      if (!f) { noteIncomplete("보조 소인수분해를 완료하지 못한 성질이 있습니다."); return { complete: false, factors: [] }; }
      stack.push(f, cur / f);
    }
    return { complete: true, factors: sortFactors(map) };
  }

  function sigmaFromFactors(factors) {
    return factors.reduce((product, {p, exp}) => product * ((p ** BigInt(exp + 1) - 1n) / (p - 1n)), 1n);
  }

  function isPerfectValue(n) {
    if (n < 2n) return false;
    if ((n & 1n) === 0n) {
      let odd = n, exponent = 0n;
      while ((odd & 1n) === 0n) { odd >>= 1n; exponent++; }
      return odd === (1n << (exponent + 1n)) - 1n && isProbablePrime(odd);
    }
    const result = quickSyncFactorize(n, 150);
    return result.complete ? sigmaFromFactors(result.factors) === 2n * n : null;
  }

  function powCapped(base, exponent, cap) {
    let result = 1n;
    while (exponent > 0n) {
      if (exponent & 1n) {
        result *= base;
        if (result > cap) return cap + 1n;
      }
      exponent >>= 1n;
      if (exponent > 0n) {
        base *= base;
        if (base > cap) base = cap + 1n;
      }
    }
    return result;
  }

  async function findLeylandPair(n) {
    const maxX = BigInt(n.toString(2).length - 1);
    const deadline = performance.now() + 2000;
    let lastYield = performance.now();
    // For fixed y the expression is strictly increasing in x.
    for (let y = 2n; 2n * powCapped(y, y, n) <= n; y++) {
      let low = y, high = maxX;
      while (low <= high) {
        const x = (low + high) >> 1n;
        const a = powCapped(x, y, n);
        const b = a > n ? n + 1n : powCapped(y, x, n - a);
        const value = a + b;
        if (value === n) return {x, y};
        if (value < n) low = x + 1n;
        else high = x - 1n;
      }
      if (performance.now() > deadline) {
        noteIncomplete("릴랜드 수: 2초 탐색 예산에 도달해 미판정");
        return null;
      }
      if (performance.now() - lastYield > 12) { await yieldSlice(); lastYield = performance.now(); }
    }
    return null;
  }

  async function findDivisorSubset(proper, target) {
    const bytes = BigInt(proper.length) * BigInt(target.toString().length * 4 + 128);
    if (!allowMemory("부분합 탐색", bytes)) return { chosen: null, exhausted: false };
    const desc = proper.slice().reverse();
    const suffix = new Array(desc.length + 1).fill(0n);
    for (let i = desc.length - 1; i >= 0; i--) suffix[i] = suffix[i + 1] + desc[i];
    const stack = [{idx: 0, rem: target, picked: null}], visited = new Set();
    const memoLimit = Math.min(50000, Number(WORK_MEMORY_BYTES / BigInt(target.toString().length * 8 + 512)));
    let nodes = 0, lastYield = performance.now();
    while (stack.length) {
      if ((nodes++ & 127) === 0) {
        if (!allowWork("부분합 탐색", 2000)) return { chosen: null, exhausted: false };
        if (performance.now() - lastYield > 12) { await yieldSlice(); lastYield = performance.now(); }
      }
      const {idx, rem, picked} = stack.pop();
      if (rem === 0n) {
        const chosen = [];
        for (let part = picked; part; part = part.next) chosen.push(part.value);
        return { chosen, exhausted: true };
      }
      if (idx >= desc.length || rem < 0n || rem > suffix[idx]) continue;
      const key = `${idx}:${rem}`;
      if (visited.has(key)) continue;
      if (visited.size < memoLimit) visited.add(key);
      stack.push({idx: idx + 1, rem, picked});
      if (desc[idx] <= rem) stack.push({idx: idx + 1, rem: rem - desc[idx], picked: {value: desc[idx], next: picked}});
    }
    return { chosen: null, exhausted: true };
  }

  // --- 경량 ECM Stage 1 (Montgomery 곡선, 큰 합성수 fallback 전용) ---
  async function ecmStage1Fallback(n, jobId) {
    const mod = (a) => { const r = a % n; return r < 0n ? r + n : r; };
    const xDBL = (P, a24) => {
      const [X, Z] = P;
      const u = mod(X + Z), v = mod(X - Z);
      const u2 = mod(u * u), v2 = mod(v * v);
      const diff = mod(u2 - v2);
      return [mod(u2 * v2), mod(diff * mod(v2 + mod(a24 * diff)))];
    };
    const xADD = (P, Q, D) => {
      const [XP, ZP] = P, [XQ, ZQ] = Q, [XD, ZD] = D;
      const u = mod(mod(XP - ZP) * mod(XQ + ZQ));
      const v = mod(mod(XP + ZP) * mod(XQ - ZQ));
      const add = mod(u + v), sub = mod(u - v);
      return [mod(ZD * mod(add * add)), mod(XD * mod(sub * sub))];
    };
    const ladder = (k, P, a24) => {
      let R0 = P, R1 = xDBL(P, a24);
      const bits = k.toString(2);
      for (let i = 1; i < bits.length; i++) {
        if (bits[i] === "0") {
          R1 = xADD(R0, R1, P);
          R0 = xDBL(R0, a24);
        } else {
          R0 = xADD(R0, R1, P);
          R1 = xDBL(R1, a24);
        }
      }
      return R0;
    };
    const B1 = 2000;
    const primes = [];
    const comp = new Uint8Array(B1 + 1);
    for (let i = 2; i <= B1; i++) {
      if (!comp[i]) {
        primes.push(i);
        for (let j = i * i; j <= B1; j += i) comp[j] = 1;
      }
    }
    for (let sigma = 6n; sigma < 18n; sigma++) {
      if (jobId !== currentJobId) return null;
      const u = mod(sigma * sigma - 5n);
      const v = mod(4n * sigma);
      const vmu = mod(v - u);
      const u3 = mod(mod(u * u) * u);
      const denom = mod(16n * mod(u3 * v));
      const g0 = gcd(denom, n);
      if (g0 > 1n && g0 < n) return g0;
      if (g0 === n) continue;
      // modular inverse via extended gcd
      let t = 0n, nt = 1n, r = n, nr = denom;
      while (nr !== 0n) { const q = r / nr; [t, nt] = [nt, t - q * nt]; [r, nr] = [nr, r - q * nr]; }
      const inv = mod(t);
      const a24 = mod(mod(mod(vmu * vmu) * vmu) * mod(3n * u + v) * inv);
      let P = [u3, mod(mod(v * v) * v)];
      for (const p of primes) {
        let pe = p;
        while (pe * p <= B1) pe *= p;
        P = ladder(BigInt(pe), P, a24);
      }
      const g = gcd(P[1], n);
      if (g > 1n && g < n) return g;
      await yieldSlice();
    }
    return null;
  }

  // --- 끊기지 않는 비동기 무제한 Brent–Pollard's Rho ---
  async function pollardRhoContinuous(n, jobId, onHeartbeat) {
    if ((n & 1n) === 0n) return 2n;
    if (isProbablePrime(n)) return n;
    const sq = isqrt(n);
    if (sq * sq === n) return sq;

    let lastYield = performance.now();
    let lastBeat = lastYield;
    let totalIters = 0;
    let triedEcm = false;

    for (let c = 1n; ; c++) {
      if (!triedEcm && totalIters >= 60000 && n >= 1000000000000000000n) {
        triedEcm = true;
        const ecmFactor = await ecmStage1Fallback(n, jobId);
        if (jobId !== currentJobId) return null;
        if (ecmFactor && ecmFactor > 1n && ecmFactor < n) return ecmFactor;
      }
      let y = (c + 2n) % n;
      if (y === 0n) y = 2n;
      const m = 128n;
      let g = 1n;
      let r = 1n;
      let q = 1n;
      let x = y;
      let ys = y;

      while (g === 1n) {
        if (jobId !== currentJobId) return null;
        x = y;
        for (let i = 0n; i < r; i++) {
          y = (y * y + c) % n;
          totalIters++;
          if ((totalIters & 4095) === 0) {
            const now = performance.now();
            if (now - lastYield >= 55) {
              if (onHeartbeat && now - lastBeat >= 350) {
                lastBeat = now;
                onHeartbeat(n, totalIters, c);
              }
              await yieldSlice();
              lastYield = performance.now();
              if (jobId !== currentJobId) return null;
            }
          }
        }

        let k = 0n;
        while (k < r && g === 1n) {
          if (jobId !== currentJobId) return null;
          ys = y;
          const limit = m < r - k ? m : r - k;
          for (let i = 0n; i < limit; i++) {
            y = (y * y + c) % n;
            const diff = x > y ? x - y : y - x;
            q = (q * diff) % n;
            totalIters++;
          }
          g = gcd(q, n);
          k += m;

          const now = performance.now();
          if (now - lastYield >= 55) {
            if (onHeartbeat && now - lastBeat >= 350) {
              lastBeat = now;
              onHeartbeat(n, totalIters, c);
            }
            await yieldSlice();
            lastYield = performance.now();
            if (jobId !== currentJobId) return null;
          }
        }
        r <<= 1n;
      }

      if (g === n) {
        do {
          ys = (ys * ys + c) % n;
          const diff = x > ys ? x - ys : ys - x;
          g = gcd(diff, n);
          totalIters++;
          if ((totalIters & 2047) === 0 && performance.now() - lastYield >= 55) {
            await yieldSlice();
            lastYield = performance.now();
            if (jobId !== currentJobId) return null;
          }
        } while (g === 1n);
      }

      if (g > 1n && g < n) return g;
    }
  }

  // --- 연속 완전 소인수분해 ---
  async function factorizeContinuous(absN, isNeg, jobId, onLiveStep) {
    const factors = new Map();
    let rem = absN;
    const signPrefix = isNeg ? "−1 × " : "";
    let lastYield = performance.now();

    function addFactor(p, count = 1) {
      const key = p.toString();
      factors.set(key, (factors.get(key) || 0) + count);
    }

    function currentExtractedExpr() {
      const list = sortFactors(factors).map(f => (f.exp === 1 ? f.pStr : `${f.pStr}^${f.exp}`));
      return list.length > 0 ? signPrefix + list.join(" × ") : (isNeg ? "−1" : "");
    }

    if ((rem & 1n) === 0n) {
      let cnt = 0;
      while ((rem & 1n) === 0n) { rem >>= 1n; cnt++; }
      addFactor(2n, cnt);
      onLiveStep({
        extractedExpr: currentExtractedExpr(),
        remainingStr: rem > 1n ? trimBigStr(rem, 26) : null,
        statusNote: `2${cnt > 1 ? "^" + cnt : ""} 분리`
      });
    }
    if (rem % 3n === 0n) {
      let cnt = 0;
      while (rem % 3n === 0n) { rem /= 3n; cnt++; }
      addFactor(3n, cnt);
      onLiveStep({
        extractedExpr: currentExtractedExpr(),
        remainingStr: rem > 1n ? trimBigStr(rem, 26) : null,
        statusNote: `3${cnt > 1 ? "^" + cnt : ""} 분리`
      });
    }

    // Check the residual before trial division: small factors often leave a prime.
    if (rem > 1n && isProbablePrime(rem)) {
      addFactor(rem);
      return sortFactors(factors);
    }
    let loops = 0;
    // Divide by primes only, then hand larger factors to Brent–Pollard rho.
    for (const d of getTrialPrimes()) {
      if (d * d > rem) break;
      if (rem % d === 0n) {
        let cnt = 0;
        while (rem % d === 0n) { rem /= d; cnt++; }
        addFactor(d, cnt);
        onLiveStep({
          extractedExpr: currentExtractedExpr(),
          remainingStr: rem > 1n ? trimBigStr(rem, 26) : null,
          statusNote: `${d}${cnt > 1 ? "^" + cnt : ""} 분리`
        });
      }
      loops++;
      if ((loops & 8191) === 0 && performance.now() - lastYield >= 55) {
        await yieldSlice();
        lastYield = performance.now();
        if (jobId !== currentJobId) return null;
      }
    }

    if (rem === 1n) return sortFactors(factors);
    if (isProbablePrime(rem)) {
      addFactor(rem, 1);
      return sortFactors(factors);
    }

    const stack = [rem];
    while (stack.length > 0) {
      if (jobId !== currentJobId) return null;
      stack.sort((a, b) => (a > b ? -1 : a < b ? 1 : 0));
      const cur = stack.pop();
      if (cur === 1n) continue;

      if (isProbablePrime(cur)) {
        addFactor(cur, 1);
        const remProd = stack.reduce((acc, v) => acc * v, 1n);
        onLiveStep({
          extractedExpr: currentExtractedExpr(),
          remainingStr: remProd > 1n ? trimBigStr(remProd, 26) : null,
          statusNote: `${trimBigStr(cur, 18)} ∈ ℙ 확정`
        });
        continue;
      }

      const sq = isqrt(cur);
      if (sq * sq === cur) {
        stack.push(sq, sq);
        continue;
      }

      const factor = await pollardRhoContinuous(cur, jobId, (targetC, iters, polyC) => {
        const remProd = stack.reduce((acc, v) => acc * v, cur);
        onLiveStep({
          extractedExpr: currentExtractedExpr(),
          remainingStr: trimBigStr(remProd, 26),
          statusNote: `Pollard ρ (${(iters / 1000).toFixed(0)}k회, c=${polyC})`
        });
      });

      if (factor === null || jobId !== currentJobId) return null;
      const cofactor = cur / factor;
      stack.push(factor, cofactor);

      const remProd = stack.reduce((acc, v) => acc * v, 1n);
      onLiveStep({
        extractedExpr: currentExtractedExpr(),
        remainingStr: trimBigStr(remProd, 26),
        statusNote: `${trimBigStr(factor, 14)} × ${trimBigStr(cofactor, 14)}`
      });
    }

    return sortFactors(factors);
  }

  // --- 전체 유도 단계(나눗셈 사다리 — 수식 전용) 생성 ---
  function buildFullDerivationSteps(absN, isNeg, sortedFactors, isPrimeAbs) {
    if (absN < 2n || isPrimeAbs) return [];
    const totalOmega = sortedFactors.reduce((acc, f) => acc + f.exp, 0);
    const signPrefix = isNeg ? "−1 × " : "";

    if (sortedFactors.length === 1 && sortedFactors[0].exp > 10) {
      const { p, pStr, exp } = sortedFactors[0];
      const r1 = absN / p;
      const r2 = r1 / p;
      const pDisp = fmtBig(pStr, 18);
      return [
        {
          divisor: pStr,
          action: `${fmtBig(absN, 26)} ÷ ${pDisp} = ${fmtBig(r1, 26)}`,
          extractedExpr: signPrefix + pStr,
          remainingExpr: fmtBig(r1, 26)
        },
        {
          divisor: pStr,
          action: `${fmtBig(r1, 26)} ÷ ${pDisp} = ${fmtBig(r2, 26)}`,
          extractedExpr: signPrefix + `${pStr} × ${pStr}`,
          remainingExpr: fmtBig(r2, 26)
        },
        {
          divisor: `×${exp}회`,
          action: `${fmtBig(absN, 24)} = ${pDisp}^${exp}`,
          extractedExpr: signPrefix + `${pStr}^${exp}`,
          remainingExpr: null,
          isFinal: true
        }
      ];
    }

    const expandSingle = totalOmega <= 12 && absN.toString().length <= 60;
    const chunks = [];
    const canDivExact = absN.toString().length <= 500;

    if (expandSingle) {
      for (const { p, pStr, exp } of sortedFactors) {
        for (let i = 0; i < exp; i++) {
          chunks.push({ p, pStr, exp: 1, label: pStr, divisorVal: canDivExact ? p : null });
        }
      }
    } else {
      for (const { p, pStr, exp } of sortedFactors) {
        const label = exp === 1 ? pStr : `${pStr}^${exp}`;
        chunks.push({
          p,
          pStr,
          exp,
          label,
          divisorVal: canDivExact ? p ** BigInt(exp) : null
        });
      }
    }

    const steps = [];
    let curRem = absN;
    const collected = [];
    const loopLimit = chunks.length >= 2 ? chunks.length - 1 : 0;

    for (let idx = 0; idx < loopLimit; idx++) {
      const ch = chunks[idx];
      const prevStr = curRem > 0n ? fmtBig(curRem, 26) : "몫";
      let nextStr = "몫";
      if (ch.divisorVal !== null && curRem > 0n) {
        curRem = curRem / ch.divisorVal;
        nextStr = fmtBig(curRem, 26);
      } else {
        curRem = 0n;
      }
      collected.push(ch.label);
      steps.push({
        divisor: ch.label,
        action: `${prevStr} ÷ ${fmtBig(ch.label, 18)} = ${nextStr}`,
        extractedExpr: signPrefix + collected.join(" × "),
        remainingExpr: nextStr
      });
    }

    const lastCh = chunks[chunks.length - 1];
    const canonical = signPrefix + sortedFactors.map(f => (f.exp === 1 ? fmtBig(f.pStr, 20) : `${fmtBig(f.pStr, 20)}^${f.exp}`)).join(" × ");

    steps.push({
      divisor: "∈ ℙ",
      action: lastCh.exp === 1
        ? `${fmtBig(lastCh.label, 24)} ∈ ℙ  ⇒  ${canonical}`
        : `${curRem > 0n ? fmtBig(curRem, 20) + " = " : ""}${lastCh.label}  ⇒  ${canonical}`,
      extractedExpr: canonical,
      remainingExpr: null,
      isFinal: true
    });

    return steps;
  }

  // --- 1단계 즉시 성질 및 순수 수식 생성 ---
  // Registry results retain false/unknown as well as displayed true results.
  function relationResult(state, formula, confidence = "proven", facts = {}) {
    return { state: state === null ? "unknown" : state ? "true" : "false", confidence, formula, evidence: formula, facts, source: "direct" };
  }

  // Presentation witnesses are optional. Their budget never changes a verdict.
  function displayWitness(n, kind, milliseconds = 15) {
    const deadline = performance.now() + milliseconds;
    let iterations = 0, exhausted = false;
    const withinBudget = () => {
      if (exhausted) return false;
      if ((++iterations & 15) === 0 && performance.now() >= deadline) exhausted = true;
      return !exhausted;
    };
    if (kind === "loeschian") {
      for (let y = 0n; 3n*y*y <= n && withinBudget(); y++) {
        const discriminant = 4n*n - 3n*y*y;
        const root = isqrt(discriminant);
        if (root*root !== discriminant || (root-y)%2n !== 0n) continue;
        const x = (root-y)/2n;
        if (x >= y && x*x+x*y+y*y === n) return [x,y];
      }
      return null;
    }
    const dimensions = kind === "three_squares" ? 3 : 2;
    let reduced = n, scale = 1n;
    if (dimensions === 3 && n > 0n) while (reduced%4n === 0n) { reduced/=4n; scale*=2n; }
    for (let a=0n; a*a*3n<=reduced && withinBudget(); a++) {
      const target = reduced-a*a;
      let b=dimensions===3?a:0n, c=isqrt(target-b*b);
      while (b<=c && withinBudget()) {
        const value=b*b+c*c;
        if (value===target) return (dimensions===3?[a,b,c]:[b,c]).map(v=>v*scale);
        if (value<target) b++; else c--;
      }
      if (dimensions===2) break;
    }
    return null;
  }

  function presentation(result, formula, witness = null) {
    result.displayFormula = formula;
    if (witness) result.displayWitness = witness.map(String);
  }

  function divisorDisplayData(n, factors) {
    const count=factors.reduce((total,f)=>total*BigInt(f.exp+1),1n);
    let divisors=count<=64n?[1n]:null;
    let unitary=factors.length<=6?[1n]:null;
    for (const {p,exp} of factors) {
      if (divisors) {
        const previous=divisors.slice();
        let power=1n;
        for (let e=1;e<=exp;e++) {power*=p;for(const d of previous)divisors.push(d*power);}
      }
      if (unitary) {const power=p**BigInt(exp);unitary=unitary.concat(unitary.map(d=>d*power));}
    }
    const sort=values=>values?.sort((a,b)=>a<b?-1:a>b?1:0);
    sort(divisors);sort(unitary);
    return {count,divisors,proper:divisors?.filter(d=>d!==n),unitaryProper:unitary?.filter(d=>d!==n)};
  }

  function displayTerms(values, mapper=value=>fmtBig(value), separator=" + ") {
    if (!values) return null;
    if (!values.length) return "0";
    const terms=values.map(mapper);
    return terms.length<=10?terms.join(separator):[...terms.slice(0,4),"…",...terms.slice(-2)].join(separator);
  }

  function explainDivisorProperties(properties,n,factors,prepared=null) {
    const data=prepared?.data || divisorDisplayData(n,factors), value=fmtBig(n);
    const sigma=prepared?.sigma ?? sigmaFromFactors(factors), properSum=sigma-n;
    const sum=displayTerms(data.divisors), proper=displayTerms(data.proper);
    for(const property of properties) {
      if (property.displayExplanation) continue;
      property.evidence ||= property.formula;
      if (property.term==="refactorable") {
        property.displayFormula=`d(${value}) = ${data.count}; ${value} / d(${value}) = ${fmtBig(n/data.count)}`;
        property.displayExplanation="d(n)은 양의 약수의 개수입니다."+(data.divisors?` 양의 약수: ${displayTerms(data.divisors, d=>fmtBig(d),", ")}.`:"");
      } else if (property.term==="arithmetic") {
        property.displayFormula=`σ(${value}) / d(${value}) = ${sum?`(${sum})`:fmtBig(sigma)} / ${data.count} = ${fmtBig(sigma/data.count)}`;
        property.displayExplanation="σ(n)은 양의 약수의 합이고, d(n)은 양의 약수의 개수입니다.";
      } else if (property.term==="harmonic_number") {
        if(data.divisors) property.displayFormula=`H(${value}) = ${data.count} / (${displayTerms(data.divisors,d=>`1/${fmtBig(d)}`)}) = ${fmtBig(n*data.count/sigma)}`;
        property.displayExplanation="H(n)은 양의 약수들의 조화평균입니다. 약수 개수를 약수들의 역수 합으로 나눕니다.";
      } else if (property.term==="almost_perfect") {
        property.displayFormula=`s(${value}) = ${proper?`${proper} = `:""}${fmtBig(properSum)} = ${value} − 1`;
        property.displayExplanation="s(n)은 자기 자신을 제외한 양의 약수의 합입니다.";
      } else if (property.term==="duffinian") {
        property.displayFormula=`gcd(${value}, σ(${value})) = gcd(${value}, ${sum?`(${sum})`:fmtBig(sigma)}) = 1`;
        property.displayExplanation="σ(n)은 양의 약수의 합입니다. gcd는 두 수의 최대공약수이며, 그 값이 1이면 서로소입니다.";
      } else if (property.term==="sublime") {
        property.displayFormula=`d(${value}) = ${data.count}; σ(${value}) = ${sum?`${sum} = `:""}${fmtBig(sigma)}`;
        property.displayExplanation="d(n)은 약수의 개수이고 σ(n)은 약수의 합입니다. 두 값이 모두 완전수입니다.";
      } else if (property.term==="superperfect") {
        property.displayExplanation="σ(n)은 양의 약수의 합입니다. 그 결과의 약수 합을 한 번 더 구하면 원래 수의 두 배가 됩니다.";
      } else if (property.term==="highly_composite") {
        property.displayExplanation="d(n)은 양의 약수의 개수입니다. 더 작은 모든 양의 정수보다 약수가 많습니다.";
      } else if (property.term==="superabundant") {
        property.displayExplanation="σ(n)은 양의 약수의 합입니다. 약수 합을 원래 수로 나눈 비율을 비교합니다.";
      } else if (property.term==="perfect_totient" || property.term==="primitive_root_modulus") {
        property.displayExplanation="φ(n)은 1부터 n까지의 정수 중 n과 서로소인 수의 개수입니다.";
      }
    }
  }

  async function collectTaxonomyFast(n, prime, publish) {
    const results = {};
    const put = (id, value, formula, confidence, facts) => { results[id] = relationResult(value, formula, confidence, facts); };
    if (n < 0n) return results;
    put("even", n % 2n === 0n, "n ≡ 0 (mod 2)");
    let reduced = n, power = 0;
    while (reduced > 0n && reduced % 4n === 0n) { reduced /= 4n; power++; }
    put("three_squares", reduced % 8n !== 7n, `n = 4^${power} × ${fmtBig(reduced)}; 축약한 수 mod 8 = ${reduced % 8n} (7이면 불가능, 그 외 가능)`);
    presentation(results.three_squares, `${fmtBig(n)} = a^2 + b^2 + c^2  (∃a,b,c ∈ ℤ_{≥0})`);
    if (n === 0n) {
      presentation(results.three_squares, "0 = 0^2 + 0^2 + 0^2", [0n,0n,0n]);
      put("two_squares", true, "0² + 0² = 0");
      put("loeschian", true, "0² + 0×0 + 0² = 0");
      publish(results);
      return results;
    }
    const binary = n.toString(2), ones = binary.split("1").length - 1;
    put("binary_balanced", ones * 2 === binary.length, `이진 표기: 1 ${ones}개, 0 ${binary.length - ones}개 (선행 0 제외)`);
    const digits = n.toString();
    const counts = Array(10).fill(0);
    for (const ch of digits) counts[Number(ch)]++;
    put("autobiographical", digits.length <= 10 && counts.every((count, i) => count === (i < digits.length ? Number(digits[i]) : 0)), `digits(n) = [${digits.length <= 10 ? digits.split("").join(", ") : "10자리 초과"}], 빈도 = [${counts.join(", ")}]`);
    const primeConfidence = isProvenPrimeBySpecialTest(n) ? "proven" : "probable";
    if (n >= 2n) {
      put("prime", prime, prime ? `소수성 검사 통과: ${fmtBig(n)}` : "소수성 검사에서 합성수 확인", prime ? primeConfidence : "proven");
      put("composite", !prime, prime ? "소수성 검사 통과" : "소수성 검사에서 합성수 확인", prime ? primeConfidence : "proven");
      presentation(results.prime, `D(${fmtBig(n)}) = {1, ${fmtBig(n)}}`);
      presentation(results.composite, `${fmtBig(n)} = a × b  (∃a,b ∈ ℤ_{≥2})`);
    }
    let residual = n - 1n, a = 0, b = 0;
    if (residual > 0n) {
      while (residual % 2n === 0n) { residual /= 2n; a++; }
      while (residual % 3n === 0n) { residual /= 3n; b++; }
    }
    put("pierpont_prime", prime && residual === 1n, `n − 1 = 2^${a} × 3^${b} × ${fmtBig(residual)}; n은 소수`, prime && residual === 1n ? primeConfidence : "proven");
    publish(results);
    await yieldSlice();
    if (results.three_squares.state === "true") {
      const witness = displayWitness(n, "three_squares", 30);
      if (witness) presentation(results.three_squares, `${fmtBig(n)} = ${witness.map(v=>`${fmtBig(v)}^2`).join(" + ")}`, witness);
      publish(results);
      await yieldSlice();
    }
    if (prime && n > 2n) {
      let lower = n - 2n, upper = n + 2n, complete = true;
      if (n === 3n) lower = 2n;
      let steps = 0;
      for (const direction of [-1n, 1n]) {
        let candidate = direction < 0n ? lower : upper;
        while (!isProbablePrime(candidate)) {
          if (!allowWork("약소수 인접 소수 탐색")) { complete = false; break; }
          candidate += 2n * direction;
          if ((++steps & 15) === 0) await yieldSlice();
        }
        if (direction < 0n) lower = candidate; else upper = candidate;
        if (!complete) break;
      }
      put("weak_prime", complete ? 2n*n < lower+upper : null, complete ? `2n = ${fmtBig(2n*n)}, 이전 소수 + 다음 소수 = ${fmtBig(lower)} + ${fmtBig(upper)} = ${fmtBig(lower+upper)}` : "인접 소수 탐색 미완료", upper < (1n << 64n) ? "proven" : "probable");
    } else put("weak_prime", false, "3 이상의 소수 조건을 만족하지 않음");
    publish(results);
    await yieldSlice();
    let coefficient = 1n, index = 0, complete = true;
    while (coefficient < n) {
      if (!allowWork("중앙 이항계수 탐색")) { complete = false; break; }
      coefficient = coefficient * 2n * BigInt(2*index + 1) / BigInt(index + 1);
      index++;
      if ((index & 127) === 0) await yieldSlice();
    }
    put("central_binomial", complete ? coefficient === n : null, `C(${2*index}, ${index}) = ${fmtBig(coefficient)}`, "proven", complete && coefficient === n ? { "central_binomial.index": index } : {});
    publish(results);
    await yieldSlice();
    // Euler's pentagonal recurrence avoids enumerating partitions.
    const partitions = [1n];
    let j = 0;
    complete = true;
    while (partitions[j] < n) {
      if (!allowWork("정수 분할수 탐색") || !allowMemory("정수 분할수 수열", BigInt(partitions.length + 1) * BigInt(digits.length * 2 + 48))) { complete = false; break; }
      j++;
      let value = 0n;
      for (let k = 1; ; k++) {
        const g1 = k*(3*k-1)/2, g2 = k*(3*k+1)/2;
        if (g1 > j) break;
        const sign = k % 2 ? 1n : -1n;
        value += sign * partitions[j-g1];
        if (g2 <= j) value += sign * partitions[j-g2];
      }
      partitions.push(value);
      if ((j & 63) === 0) await yieldSlice();
    }
    put("partition_number", complete ? partitions[j] === n : null, `p(${n === 1n ? "0) = p(1" : j}) = ${fmtBig(partitions[j])}`, "proven", complete && partitions[j] === n ? { indices: n === 1n ? [0, 1] : [j] } : {});
    publish(results);
    return results;
  }

  function collectTaxonomyFactors(n, factors) {
    const results = {};
    if (n <= 0n) return results;
    const proven = factors.every(f => isProvenPrimeBySpecialTest(f.p));
    const confidence = proven ? "proven" : "probable";
    const put = (id, value, formula, facts = {}) => { results[id] = relationResult(value, formula, confidence, facts); };
    const omega = factors.reduce((s, f) => s + f.exp, 0);
    const sigma = factors.reduce((s, f) => s * (f.p ** BigInt(f.exp+1) - 1n)/(f.p-1n), 1n);
    const unitary = factors.reduce((s, f) => s*(1n + f.p**BigInt(f.exp)), 1n);
    const phi = factors.reduce((s, f) => s/f.p*(f.p-1n), n);
    const cost = n === 1n ? 1 : factors.reduce((s, f) => s + f.pStr.length + (f.exp > 1 ? String(f.exp).length : 0), 0);
    const digits = n.toString();
    const primePower = factors.length === 1;
    const factorExpr = factors.map(f => `${fmtBig(f.p)}^${f.exp}`).join(" × ") || "1";
    const prime = omega === 1;
    if (n >= 2n) {
      put("prime", prime, `${fmtBig(n)} = ${factorExpr}`);
      put("composite", !prime, `${fmtBig(n)} = ${factorExpr}`);
      // Finding two factors proves compositeness even if their primality is tentative.
      if (!prime) results.composite.confidence = "proven";
      put("prime_power", primePower, `${fmtBig(n)} = ${factorExpr}`, primePower ? { "prime_power.e": factors[0].exp } : {});
      put("composite_prime_power", primePower && omega >= 2, `${fmtBig(n)} = ${factorExpr}`);
      put("semiprime", omega === 2, `Ω(n) = ${omega}; n = ${factorExpr}`);
      const expanded = omega === 2 ? factors.flatMap(f => Array(f.exp).fill(f)) : [];
      const brilliant = omega === 2 && expanded[0].pStr.length === expanded[1].pStr.length;
      put("brilliant", brilliant, brilliant ? `${fmtBig(n)} = ${fmtBig(expanded[0].p)} × ${fmtBig(expanded[1].p)}; 두 소인수 ${expanded[0].pStr.length}자리` : "중복을 포함한 두 소인수의 자릿수가 같지 않음", brilliant ? { "brilliant.p": expanded[0].pStr, "brilliant.q": expanded[1].pStr } : {});
      const max = factors.length ? factors[factors.length-1].p : 0n;
      put("unusual", max*max > n, `최대 소인수 P = ${fmtBig(max)}, P² ${max*max > n ? ">" : "≤"} n`);
      const eg = factors.reduce((s, f) => gcd(s, BigInt(f.exp)), 0n);
      put("perfect_power", eg >= 2n, `소인수 지수들의 최대공약수 = ${eg}; n = ${factorExpr}`);
      const denominator = sigma-n-1n;
      const hyper = denominator > 0n && (n-1n) % denominator === 0n;
      const k = hyper ? (n-1n)/denominator : 0n;
      put("hyperperfect", hyper, hyper ? `n = 1 + ${fmtBig(k)} × (σ(n) − n − 1)` : "(n−1)/(σ(n)−n−1)이 양의 정수가 아님", hyper ? { "hyperperfect.k": k.toString() } : {});
      // k can exceed Number precision; conditional comparisons use exact decimal integers.
      if (hyper && k <= BigInt(Number.MAX_SAFE_INTEGER)) results.hyperperfect.facts["hyperperfect.k"] = Number(k);
      const product = [...digits].reduce((s, ch) => s*BigInt(ch), 1n);
      const factorSum = factors.reduce((s, f) => s + f.p*BigInt(f.exp), 0n);
      put("rhonda", product === 10n*factorSum, `십진 자릿수 곱 = ${fmtBig(product)}, 10 × 소인수 합(중복 포함) = ${fmtBig(10n*factorSum)}`);
    }
    put("powerful", factors.every(f => f.exp >= 2), `n = ${factorExpr}; 모든 소인수 지수 ≥ 2 (1 포함)`);
    put("squarefree", factors.every(f => f.exp === 1), `n = ${factorExpr}; 모든 소인수 지수 = 1 (1 포함)`);
    put("cyclic_order", gcd(n, phi) === 1n, `gcd(n, φ(n)) = gcd(${fmtBig(n)}, ${fmtBig(phi)}) = ${gcd(n, phi)}`);
    for (const [id, cmp] of [["deficient", -1], ["perfect", 0], ["abundant", 1]]) put(id, (sigma < 2n*n ? -1 : sigma > 2n*n ? 1 : 0) === cmp, `σ(n) = ${fmtBig(sigma)}, 2n = ${fmtBig(2n*n)}`);
    for (const [id, cmp] of [["unitary_deficient", -1], ["unitary_perfect", 0], ["unitary_abundant", 1]]) put(id, (unitary < 2n*n ? -1 : unitary > 2n*n ? 1 : 0) === cmp, `σ*(n) = ∏(1+p^e) = ${fmtBig(unitary)}, 2n = ${fmtBig(2n*n)}`);
    for (const [id, cmp] of [["frugal", -1], ["equidigital", 0], ["extravagant", 1]]) put(id, (cost < digits.length ? -1 : cost > digits.length ? 1 : 0) === cmp, `소인수분해 표기 숫자 ${cost}개, 원래 ${digits.length}자리 (기호·지수 1 제외)`);
    put("two_squares", factors.every(f => f.p % 4n !== 3n || f.exp % 2 === 0), "3 mod 4인 모든 소인수의 지수가 짝수이면 두 제곱수 합");
    put("loeschian", factors.every(f => f.p % 3n !== 2n || f.exp % 2 === 0), "2 mod 3인 모든 소인수의 지수가 짝수이면 x²+xy+y² 꼴");
    put("hypotenuse", factors.some(f => f.p % 4n === 1n), "1 mod 4인 소인수가 존재하면 양의 정수 직각삼각형의 빗변");
    // Keep theorem/factorization evidence above; show the defining form below.
    presentation(results.two_squares, `${fmtBig(n)} = a^2 + b^2  (∃a,b ∈ ℤ_{≥0})`);
    presentation(results.loeschian, `${fmtBig(n)} = x^2 + xy + y^2  (∃x,y ∈ ℤ_{≥0})`);
    presentation(results.hypotenuse, `a^2 + b^2 = ${fmtBig(n)}^2  (∃a,b ∈ ℤ_{≥1})`);
    presentation(results.cyclic_order, `∀G : |G| = ${fmtBig(n)} ⇒ G ≅ ℤ/${fmtBig(n)}ℤ`);
    for (const id of ["two_squares", "loeschian"]) {
      if (results[id].state !== "true") continue;
      const witness = displayWitness(n, id);
      if (!witness) continue;
      const [a,b]=witness;
      const expression = id === "two_squares" ? `${fmtBig(a)}^2 + ${fmtBig(b)}^2` : `${fmtBig(a)}^2 + ${fmtBig(a)}×${fmtBig(b)} + ${fmtBig(b)}^2`;
      presentation(results[id], `${fmtBig(n)} = ${expression}`, witness);
    }
    if (results.hypotenuse.state === "true") {
      const p=factors.find(f=>f.p%4n===1n).p;
      const pair=displayWitness(p,"two_squares");
      if (pair && pair[0]>0n && pair[1]>0n) {
        const [u,v]=pair, multiplier=n/p;
        const a=multiplier*absBig(u*u-v*v), b=multiplier*2n*u*v;
        if (a>0n && b>0n && a*a+b*b===n*n) presentation(results.hypotenuse, `${fmtBig(a)}^2 + ${fmtBig(b)}^2 = ${fmtBig(n)}^2`, [a,b,n]);
      }
    }
    if (n>=2n) {
      const exponent=factors.reduce((s,f)=>gcd(s,BigInt(f.exp)),0n);
      if (results.perfect_power.state === "true") {
        const base=factors.reduce((s,f)=>s*f.p**(BigInt(f.exp)/exponent),1n);
        presentation(results.perfect_power, `${fmtBig(n)} = ${fmtBig(base)}^${exponent}`, [base,exponent]);
      }
      if (results.hyperperfect.state === "true") presentation(results.hyperperfect, `${fmtBig(n)} = 1 + ${results.hyperperfect.facts["hyperperfect.k"]} × (${fmtBig(sigma)} − ${fmtBig(n)} − 1)`);
    }
    const divisorIllustration=divisorDisplayData(n,factors);
    for (const id of ["deficient","perfect","abundant"]) {
      const sign=id==="deficient"?"<":id==="perfect"?"=":">";
      const terms=displayTerms(divisorIllustration.proper);
      presentation(results[id], `s(${fmtBig(n)}) = ${terms?(terms===fmtBig(sigma-n)?"":`${terms} = `):`σ(${fmtBig(n)}) − ${fmtBig(n)} = `}${sign==="="?fmtBig(n):`${fmtBig(sigma-n)} ${sign} ${fmtBig(n)}`}`);
      results[id].displayExplanation="s(n)은 자기 자신을 제외한 양의 약수의 합입니다.";
    }
    for (const id of ["unitary_deficient","unitary_perfect","unitary_abundant"]) {
      const sign=id==="unitary_deficient"?"<":id==="unitary_perfect"?"=":">";
      const terms=displayTerms(divisorIllustration.unitaryProper);
      presentation(results[id], `s*(${fmtBig(n)}) = ${terms?(terms===fmtBig(unitary-n)?"":`${terms} = `):`σ*(${fmtBig(n)}) − ${fmtBig(n)} = `}${sign==="="?fmtBig(n):`${fmtBig(unitary-n)} ${sign} ${fmtBig(n)}`}`);
      results[id].displayExplanation="s*(n)은 자기 자신을 제외한 유니타리 약수의 합입니다. 유니타리 약수 d는 d와 n/d가 서로소인 약수입니다.";
      if(divisorIllustration.unitaryProper) results[id].displayDivisors=divisorIllustration.unitaryProper.map(String);
    }
    return results;
  }

  async function collectFastProperties(n, onProgress = () => {}) {
    workStarts = new Map();
    const absN = absBig(n);
    const isNeg = n < 0n;
    const isZero = n === 0n;
    const isPos = n > 0n;
    const absStr = absN.toString(10);
    const binStr = absN.toString(2);
    const len = absStr.length;
    const nDisp = fmtBig(n, 20);
    const absDisp = fmtBig(absN, 20);

    const groups = {
      fundamental: [],
      primeTraits: [],
      algebraic: [],
      digits: []
    };

    let relationResults = {};

    // 1) 부호·단수·홀짝·소수성
    if (isPos) {
      groups.fundamental.push({ name: "양의 정수 (자연수)", term: "sign", formula: `${nDisp} > 0  (${nDisp} ∈ ℕ)` });
    } else if (isZero) {
      groups.fundamental.push({ name: "영 (Zero)", term: "sign", formula: `n = 0` });
    } else {
      groups.fundamental.push({ name: "음의 정수", term: "sign", formula: `${nDisp} < 0  (${nDisp} ∈ ℤ⁻)` });
    }

    if (absN === 1n) {
      groups.fundamental.push({
        name: "단수 (가역원)",
        term: "sign",
        highlight: true,
        formula: isPos ? `1 × 1 = 1` : `(−1) × (−1) = 1`
      });
    }

    if ((absN & 1n) === 0n) {
      const q = n / 2n;
      const qStr = q < 0n ? `(${fmtBig(q, 18)})` : fmtBig(q, 18);
      groups.fundamental.push({
        name: "짝수",
        term: "parity",
        formula: `${nDisp} = 2 × ${qStr}  (≡ 0 mod 2)`
      });
    } else {
      const q = (n - 1n) / 2n;
      const qStr = q < 0n ? `(${fmtBig(q, 18)})` : fmtBig(q, 18);
      groups.fundamental.push({
        name: "홀수",
        term: "parity",
        formula: `${nDisp} = 2 × ${qStr} + 1  (≡ 1 mod 2)`
      });
    }

    let isPrimeAbs = false;
    if (absN >= 2n) {
      isPrimeAbs = isProbablePrime(absN);
      if (isPos) {
        groups.fundamental.push({
          name: isPrimeAbs ? "소수" : "합성수",
          term: "primality",
          highlight: isPrimeAbs,
          id: isPrimeAbs ? "prime" : "composite",
          formula: isPrimeAbs ? `양의 약수 = {1, ${nDisp}}` : `1 < d < ${nDisp} 인 약수 존재`
        });
      } else {
        groups.fundamental.push({
          name: isPrimeAbs ? "음의 소원 (−p)" : "음의 합성 정수",
          term: "primality",
          highlight: isPrimeAbs,
          id: isPrimeAbs ? "neg_prime" : "neg_composite",
          formula: isPrimeAbs ? `${nDisp} = −1 × ${absDisp}  (${absDisp} ∈ ℙ)` : `|${nDisp}| = ${absDisp} ∉ ℙ`
        });
      }
    }

    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    relationResults = await collectTaxonomyFast(n, isPrimeAbs, partial => {
      relationResults = { ...partial };
      onProgress({ isPrimeAbs, groups, relationResults });
    });
    if (!isNeg) {
      const sum = sumDecimalDigitsStr(absStr);
      if (sum ** 3n === n) groups.digits.push({ name: "듀드니 수", term: "dudeney", formula: `S_10(${nDisp})^3 = ${sum}^3 = ${nDisp}` });
    }
    if (isPos) {
      let prefix = 0n, polydivisible = true, rising = false, falling = false;
      for (let i = 0; i < len; i++) {
        prefix = prefix * 10n + BigInt(absStr[i]);
        if (prefix % BigInt(i + 1) !== 0n) polydivisible = false;
        if (i > 0) {
          if (absStr[i] > absStr[i - 1]) rising = true;
          if (absStr[i] < absStr[i - 1]) falling = true;
        }
      }
      if (polydivisible) groups.digits.push({ name: "다중가분수", term: "polydivisible", formula: `∀k = 1..${len} : 앞 k자리 수 ≡ 0 (mod k)` });
      if (rising && falling) groups.digits.push({ name: "바운시 수", term: "bouncy", formula: `digits(${nDisp})에 증가·감소 방향이 모두 존재` });
      if (len >= 3) {
        const ends = BigInt(absStr[0] + absStr[len - 1]);
        if (n % ends === 0n) groups.digits.push({ name: "갭풀 수", term: "gapful", formula: `${nDisp} ÷ ${ends} = ${fmtBig(n / ends)}` });
      }
      if (len === 3) {
        const joined = `${n}${2n * n}${3n * n}`;
        if (joined.split("").sort().join("") === "123456789") groups.digits.push({ name: "매혹수", term: "fascinating", formula: `${n}, ${2n * n}, ${3n * n} ⇒ ${joined} (1..9 한 번씩)` });
      }
      if (isPerfectSquare(n)) {
        const root = isqrt(n).toString();
        if (/^1+$/.test(root)) groups.algebraic.push({ name: "뎀로 수", term: "demlo", formula: `${fmtBig(root)}^2 = ${nDisp}` });
      }
    }
    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    // 2) 소수 세부 성질 + 수식
    if (isPos && isPrimeAbs) {
      if (n === 2n) {
        groups.primeTraits.push({ name: "유일한 짝수 소수", term: "primality", highlight: true, formula: `2 ∈ ℙ ∩ 2ℤ` });
      } else if (n % 4n === 1n) {
        groups.primeTraits.push({
          name: "피타고라스 소수",
          term: "pythagorean_gaussian_prime",
          formula: `${nDisp} = 4 × ${fmtBig((n - 1n) / 4n, 16)} + 1  (≡ 1 mod 4)`
        });
      } else {
        groups.primeTraits.push({
          name: "가우스 소수",
          term: "pythagorean_gaussian_prime",
          formula: `${nDisp} = 4 × ${fmtBig((n - 3n) / 4n, 16)} + 3  (≡ 3 mod 4)`
        });
      }

      if (n >= 3n) {
        const tLow = n - 2n >= 2n && isProbablePrime(n - 2n);
        const tHigh = isProbablePrime(n + 2n);
        if (tLow || tHigh) {
          const eq = tLow && tHigh
            ? `(${fmtBig(n - 2n, 14)}, ${nDisp}, ${fmtBig(n + 2n, 14)}) ∈ ℙ³`
            : tLow
              ? `${nDisp} − 2 = ${fmtBig(n - 2n, 16)} ∈ ℙ`
              : `${nDisp} + 2 = ${fmtBig(n + 2n, 16)} ∈ ℙ`;
          groups.primeTraits.push({ name: "쌍둥이 소수", term: "twin_cousin_sexy", highlight: true, formula: eq });
        }

        const cLow = n - 4n >= 2n && isProbablePrime(n - 4n);
        const cHigh = isProbablePrime(n + 4n);
        if (cLow || cHigh) {
          const eq = cLow
            ? `${nDisp} − 4 = ${fmtBig(n - 4n, 16)} ∈ ℙ`
            : `${nDisp} + 4 = ${fmtBig(n + 4n, 16)} ∈ ℙ`;
          groups.primeTraits.push({ name: "사촌 소수", term: "twin_cousin_sexy", formula: eq });
        }

        const sLow = n - 6n >= 2n && isProbablePrime(n - 6n);
        const sHigh = isProbablePrime(n + 6n);
        if (sLow || sHigh) {
          const eq = sLow
            ? `${nDisp} − 6 = ${fmtBig(n - 6n, 16)} ∈ ℙ`
            : `${nDisp} + 6 = ${fmtBig(n + 6n, 16)} ∈ ℙ`;
          groups.primeTraits.push({ name: "섹시 소수", term: "twin_cousin_sexy", formula: eq });
        }
      }

      if (isProbablePrime(2n * n + 1n)) {
        groups.primeTraits.push({
          name: "소피 제르맹 소수",
          term: "sophie_safe_chen",
          highlight: true,
          formula: `2 × ${nDisp} + 1 = ${fmtBig(2n * n + 1n, 18)} ∈ ℙ`
        });
      }
      if (n > 2n && isProbablePrime((n - 1n) / 2n)) {
        groups.primeTraits.push({
          name: "안전 소수",
          term: "sophie_safe_chen",
          highlight: true,
          formula: `(${nDisp} − 1) ÷ 2 = ${fmtBig((n - 1n) / 2n, 18)} ∈ ℙ`
        });
      }

      if (len >= 2) {
        const revStr = absStr.split("").reverse().join("");
        if (absStr === revStr) {
          groups.primeTraits.push({
            name: "회문 소수",
            term: "emirp_palprime",
            highlight: true,
            formula: `${len <= 20 ? absStr : nDisp} = rev(${len <= 20 ? absStr : "n"}) ∈ ℙ`
          });
        } else {
          const revVal = BigInt(revStr);
          if (isProbablePrime(revVal)) {
            groups.primeTraits.push({
              name: "뒤집어도 소수 (Emirp)",
              term: "emirp_palprime",
              highlight: true,
              formula: `rev(${len <= 18 ? absStr : "n"}) = ${fmtBig(revVal, 18)} ∈ ℙ`
            });
          }
        }
      }

      if (((n + 1n) & n) === 0n) {
        const exp = (n + 1n).toString(2).length - 1;
        groups.primeTraits.push({
          name: "메르센 소수",
          term: "mersenne_fermat",
          highlight: true,
          formula: `M_${exp} = 2^${exp} − 1 = ${nDisp} ∈ ℙ`
        });
      }

      // 페르마 소수: F_k = 2^(2^k) + 1 ∈ ℙ
      if (n >= 3n) {
        const nm1 = n - 1n;
        if ((nm1 & (nm1 - 1n)) === 0n) {
          const e = nm1.toString(2).length - 1;
          if (e >= 1 && (e & (e - 1)) === 0) {
            const k = Math.round(Math.log2(e));
            groups.primeTraits.push({
              name: "페르마 소수",
              term: "mersenne_fermat",
              highlight: true,
              formula: `F_${k} = 2^(2^${k}) + 1 = ${nDisp} ∈ ℙ`
            });
          }
        }
      }

      // 쿠반 소수 (1종: 3y^2 + 3y + 1 = (y+1)^3 − y^3, 2종: 3y^2 + 6y + 4 = ((y+2)^3 − y^3)/2)
      if (n >= 7n) {
        const d1 = 12n * n - 3n;
        if (isPerfectSquare(d1)) {
          const r = isqrt(d1);
          if (r >= 9n && (r - 3n) % 6n === 0n) {
            const y = (r - 3n) / 6n;
            groups.primeTraits.push({
              name: "쿠반 소수",
              term: "cuban_carol_kynea",
              highlight: true,
              formula: `${fmtBig(y + 1n, 12)}^3 − ${fmtBig(y, 12)}^3 = ${nDisp} ∈ ℙ`
            });
          }
        }
        const d2 = 12n * n - 12n;
        if (d2 > 0n && isPerfectSquare(d2)) {
          const r = isqrt(d2);
          if (r >= 12n && (r - 6n) % 6n === 0n) {
            const y = (r - 6n) / 6n;
            groups.primeTraits.push({
              name: "쿠반 소수",
              term: "cuban_carol_kynea",
              highlight: true,
              formula: `(${fmtBig(y + 2n, 12)}^3 − ${fmtBig(y, 12)}^3) ÷ 2 = ${nDisp} ∈ ℙ`
            });
          }
        }
      }

      // 캐롤 소수: (2^k − 1)^2 − 2 ∈ ℙ (k >= 2) & 키네아 소수: (2^k + 1)^2 − 2 ∈ ℙ (k >= 1)
      if (n >= 7n && isPerfectSquare(n + 2n)) {
        const m = isqrt(n + 2n);
        const mp1 = m + 1n;
        if (mp1 >= 4n && (mp1 & (mp1 - 1n)) === 0n) {
          const k = mp1.toString(2).length - 1;
          groups.primeTraits.push({
            name: "캐롤 소수",
            term: "cuban_carol_kynea",
            highlight: true,
            formula: `(2^${k} − 1)^2 − 2 = ${nDisp} ∈ ℙ`
          });
        }
        const mm1 = m - 1n;
        if (mm1 >= 2n && (mm1 & (mm1 - 1n)) === 0n) {
          const k = mm1.toString(2).length - 1;
          groups.primeTraits.push({
            name: "키네아 소수",
            term: "cuban_carol_kynea",
            highlight: true,
            formula: `(2^${k} + 1)^2 − 2 = ${nDisp} ∈ ℙ`
          });
        }
      }

      // 아이젠슈타인 소수 (정수): p ≡ 2 (mod 3)
      if (n % 3n === 2n) {
        groups.primeTraits.push({
          name: "아이젠슈타인 소수",
          term: "eisenstein_prime",
          formula: `${nDisp} ≡ 2 (mod 3)`
        });
      }

      // 가법 소수: p ∈ ℙ 이고 s_10(p) ∈ ℙ
      {
        let pDigitSum = 0n;
        for (let i = 0; i < absStr.length; i++) pDigitSum += BigInt(absStr.charCodeAt(i) - 48);
        if (pDigitSum >= 2n && isProbablePrime(pDigitSum)) {
          groups.primeTraits.push({
            name: "가법 소수",
            term: "additive_prime",
            highlight: len >= 2,
            formula: `s_10(${nDisp}) = ${fmtBig(pDigitSum)} ∈ ℙ`,
            displayExplanation: "s₁₀(n)은 n의 십진 각 자릿수의 합입니다."
          });
        }
      }

      // 타비트 소수: 3·2^k − 1 ∈ ℙ
      if ((n + 1n) % 3n === 0n) {
        const q = (n + 1n) / 3n;
        if (q >= 1n && (q & (q - 1n)) === 0n) {
          const k = q.toString(2).length - 1;
          groups.primeTraits.push({
            name: "타비트 소수",
            term: "thabit_number",
            highlight: true,
            formula: `3 × 2^${k} − 1 = ${nDisp} ∈ ℙ`
          });
        }
      }

      // 레퓨닛 소수: R_k = (10^k − 1)/9 ∈ ℙ
      if (len >= 2 && /^1+$/.test(absStr)) {
        groups.primeTraits.push({
          name: "레퓨닛 소수",
          term: "repdigit_pandigital",
          highlight: true,
          formula: `R_${len} = (10^${len} − 1) ÷ 9 = ${nDisp} ∈ ℙ`
        });
      }

      // 순열 소수 (Permutable prime): 모든 자릿수 순열이 소수
      if (len === 1 || (len >= 2 && /^1+$/.test(absStr))) {
        groups.primeTraits.push({
          name: "순열 소수",
          term: "permutable_prime",
          highlight: len >= 2,
          formula: `모든 자릿수 순열 ∈ ℙ (${nDisp})`
        });
      } else if (len >= 2 && len <= 6 && /^[1379]+$/.test(absStr)) {
        const chars = absStr.split("").sort();
        const used = new Array(len).fill(false);
        let allPermPrime = true;
        const permExamples = [];
        const dfsPerm = (cur) => {
          if (!allPermPrime) return;
          if (cur.length === len) {
            const v = BigInt(cur);
            if (!isProbablePrime(v)) { allPermPrime = false; return; }
            if (permExamples.length < 4) permExamples.push(cur);
            return;
          }
          for (let i = 0; i < len; i++) {
            if (used[i] || (i > 0 && chars[i] === chars[i - 1] && !used[i - 1])) continue;
            used[i] = true;
            dfsPerm(cur + chars[i]);
            used[i] = false;
          }
        };
        dfsPerm("");
        if (allPermPrime) {
          groups.primeTraits.push({
            name: "순열 소수",
            term: "permutable_prime",
            highlight: true,
            formula: `{${permExamples.join(", ")}${len > 2 ? ", …" : ""}} ⊂ ℙ`
          });
        }
      }

      // NSW 소수 (Newman-Shanks-Williams prime): S_{2m+1} ∈ ℙ
      if (n >= 7n) {
        let sPrev = 1n, sCur = 1n;
        for (let idx = 2; allowWork("NSW 소수 탐색"); idx++) {
          const sNext = 2n * sCur + sPrev;
          if (sNext === n) {
            if ((idx & 1) === 1) {
              groups.primeTraits.push({
                name: "NSW 소수",
                term: "nsw_prime",
                highlight: true,
                formula: `S_${idx} = ${nDisp} ∈ ℙ`
              });
            }
            break;
          }
          if (sNext > n) break;
          sPrev = sCur; sCur = sNext;
        }
      }

      // 소수 삼중쌍 (p, p+2, p+6) 또는 (p, p+4, p+6) & 소수 사중쌍 (p, p+2, p+6, p+8)
      if (n >= 5n) {
        const isP = (x) => x >= 2n && isProbablePrime(x);
        const quadStarts = [n, n - 2n, n - 6n, n - 8n];
        let foundQuad = null;
        for (const q0 of quadStarts) {
          if (q0 >= 5n && isP(q0) && isP(q0 + 2n) && isP(q0 + 6n) && isP(q0 + 8n)) {
            foundQuad = q0;
            break;
          }
        }
        if (foundQuad !== null) {
          groups.primeTraits.push({
            name: "소수 사중쌍",
            term: "prime_tuple",
            highlight: true,
            formula: `(${fmtBig(foundQuad, 12)}, ${fmtBig(foundQuad + 2n, 12)}, ${fmtBig(foundQuad + 6n, 12)}, ${fmtBig(foundQuad + 8n, 12)}) ⊂ ℙ`
          });
        }
        const triPatterns = [
          [n, n + 2n, n + 6n], [n - 2n, n, n + 4n], [n - 6n, n - 4n, n],
          [n, n + 4n, n + 6n], [n - 4n, n, n + 2n], [n - 6n, n - 2n, n]
        ];
        for (const [t1, t2, t3] of triPatterns) {
          if (t1 >= 5n && isP(t1) && isP(t2) && isP(t3)) {
            groups.primeTraits.push({
              name: "소수 삼중쌍",
              term: "prime_tuple",
              formula: `(${fmtBig(t1, 12)}, ${fmtBig(t2, 12)}, ${fmtBig(t3, 12)}) ⊂ ℙ`
            });
            break;
          }
        }
      }

      if (true) {
        const np2 = n + 2n;
        if (isProbablePrime(np2)) {
          groups.primeTraits.push({
            name: "첸 소수",
            term: "sophie_safe_chen",
            formula: `${nDisp} + 2 = ${fmtBig(np2, 18)} ∈ ℙ`
          });
        } else {
          const qf = quickSyncFactorize(np2, 120);
          if (qf.complete) {
            const om = qf.factors.reduce((a, x) => a + x.exp, 0);
            if (om === 2) {
              const semi = qf.factors.map(x => (x.exp === 2 ? `${fmtBig(x.pStr)}^2` : fmtBig(x.pStr))).join(" × ");
              groups.primeTraits.push({
                name: "첸 소수",
                term: "sophie_safe_chen",
                formula: `${nDisp} + 2 = ${semi}  (Ω = 2)`
              });
            }
          }
        }
      }

      if (n !== 2n && n !== 5n) {
        const pm1 = n - 1n;
        const pf = quickSyncFactorize(pm1, 150);
        if (pf.complete) {
          let isFull = true;
          for (const { p: q } of pf.factors) {
            if (modPow(10n, pm1 / q, n) === 1n) { isFull = false; break; }
          }
          if (isFull) {
            groups.primeTraits.push({
              name: "전임 순환소수",
              term: "full_reptend",
              highlight: true,
              formula: `ord_{${nDisp}}(10) = ${nDisp} − 1 = ${fmtBig(pm1, 18)}`
            });
          }
        }
      }

      // 좌절단·우절단·양방향 절단 소수 및 순환 소수 (두 자리 이상 소수)
      if (len >= 2) {
        let isLeftTrunc = !absStr.includes("0");
        const leftChain = [nDisp];
        if (isLeftTrunc) {
          for (let i = 1; i < len; i++) {
            if (!allowWork("좌절단 소수 검사")) { isLeftTrunc = false; break; }
            const sub = BigInt(absStr.slice(i));
            if (!isProbablePrime(sub)) { isLeftTrunc = false; break; }
            if (leftChain.length < 6) leftChain.push(fmtBig(sub));
          }
        }

        let isRightTrunc = true;
        const rightChain = [nDisp];
        for (let i = 1; i < len; i++) {
          if (!allowWork("우절단 소수 검사")) { isRightTrunc = false; break; }
          const sub = BigInt(absStr.slice(0, len - i));
          if (!isProbablePrime(sub)) { isRightTrunc = false; break; }
          if (rightChain.length < 6) rightChain.push(fmtBig(sub));
        }

        if (isLeftTrunc && isRightTrunc) {
          groups.primeTraits.push({
            name: "양방향 절단 소수",
            term: "truncatable_circular",
            highlight: true,
            formula: `${leftChain.join(", ")} ∈ ℙ  &  ${rightChain.join(", ")} ∈ ℙ`
          });
        } else if (isLeftTrunc) {
          groups.primeTraits.push({
            name: "좌절단 소수",
            term: "truncatable_circular",
            highlight: true,
            formula: `${leftChain.join(" → ")}${len > 6 ? " → …" : ""} ∈ ℙ`
          });
        } else if (isRightTrunc) {
          groups.primeTraits.push({
            name: "우절단 소수",
            term: "truncatable_circular",
            highlight: true,
            formula: `${rightChain.join(" → ")}${len > 6 ? " → …" : ""} ∈ ℙ`
          });
        }

        // 순환 소수 (Circular Prime)
        if (!absStr.includes("0")) {
          let isCirc = true;
          const rots = [nDisp];
          for (let i = 1; i < len; i++) {
            if (!allowWork("순환 소수 검사")) { isCirc = false; break; }
            const rotStr = absStr.slice(i) + absStr.slice(0, i);
            const rotVal = BigInt(rotStr);
            if (!isProbablePrime(rotVal)) { isCirc = false; break; }
            if (rots.length < 6 && rotStr !== absStr) rots.push(fmtBig(rotVal));
          }
          if (isCirc) {
            groups.primeTraits.push({
              name: "순환 소수",
              term: "truncatable_circular",
              highlight: true,
              formula: `${rots.join(", ")}${len > 6 ? ", …" : ""} ∈ ℙ`
            });
          }
        }
      }

      // 고립 소수 (Isolated Prime: p - 2 와 p + 2 가 모두 소수가 아닌 소수)
      {
        const lowP = n >= 4n && isProbablePrime(n - 2n);
        const highP = isProbablePrime(n + 2n);
        if (!lowP && !highP) {
          groups.primeTraits.push({
            name: "고립 소수",
            term: "isolated_strong_prime",
            formula: n === 2n ? `0, 4 ∉ ℙ` : `${fmtBig(n - 2n, 14)}, ${fmtBig(n + 2n, 14)} ∉ ℙ`
          });
        }
      }

      // 균형 소수 및 강소수 (Balanced & Strong Prime)
      if (n >= 5n) {
        let pPrev = null, pNext = null;
        for (let c = n - 2n, steps = 0; c >= 3n && allowWork("앞 소수 탐색"); c -= 2n, steps++) {
          if (isProbablePrime(c)) { pPrev = c; break; }
        }
        for (let c = n + 2n, steps = 0; allowWork("뒤 소수 탐색"); c += 2n, steps++) {
          if (isProbablePrime(c)) { pNext = c; break; }
        }
        if (pPrev !== null && pNext !== null) {
          if (pPrev + pNext === 2n * n) {
            groups.primeTraits.push({
              name: "균형 소수",
              term: "balanced_prime",
              highlight: true,
              formula: `(${fmtBig(pPrev, 14)} + ${fmtBig(pNext, 14)}) ÷ 2 = ${nDisp}`
            });
          } else if (n >= 11n && 2n * n > pPrev + pNext) {
            groups.primeTraits.push({
              name: "강소수",
              term: "isolated_strong_prime",
              formula: `${nDisp} > (${fmtBig(pPrev, 14)} + ${fmtBig(pNext, 14)}) ÷ 2`
            });
          }
        }
      }

      // 와그스태프 소수 (Wagstaff Prime: (2^q + 1) / 3 = n, q는 홀수 소수)
      if (n >= 3n) {
        const wCand = 3n * n - 1n;
        if ((wCand & (wCand - 1n)) === 0n) {
          const qExp = BigInt(wCand.toString(2).length - 1);
          if (qExp >= 3n && (qExp & 1n) === 1n && isProbablePrime(qExp)) {
            groups.primeTraits.push({
              name: "와그스태프 소수",
              term: "wagstaff_prime",
              highlight: true,
              formula: `(2^${qExp} + 1) ÷ 3 = ${nDisp} ∈ ℙ  (${qExp} ∈ ℙ)`
            });
          }
        }
      }

      // 팩토리얼 소수 (k! ± 1) 및 소수계승·유클리드 소수 (p# ± 1)
      if (true) {
        let f = 1n;
        for (let k = 1n; allowWork("계승·수열 판정"); k++) {
          f *= k;
          if (f - 1n === n && k >= 3n) {
            groups.primeTraits.push({ name: "팩토리얼 소수", term: "factorial_primorial_prime", highlight: true, formula: `${k}! − 1 = ${nDisp} ∈ ℙ` });
            break;
          }
          if (f + 1n === n) {
            groups.primeTraits.push({ name: "팩토리얼 소수", term: "factorial_primorial_prime", highlight: true, formula: `${k}! + 1 = ${nDisp} ∈ ℙ` });
            break;
          }
          if (f - 1n > n) break;
        }

        let pm = 1n;
        for (const sp of [2n, 3n, ...getTrialPrimes()]) {
          pm *= sp;
          if (pm + 1n === n) {
            groups.primeTraits.push({ name: "유클리드 소수 (소수계승 소수)", term: "factorial_primorial_prime", highlight: true, formula: `${sp}# + 1 = ${nDisp} ∈ ℙ` });
            break;
          }
          if (pm - 1n === n && sp >= 3n) {
            groups.primeTraits.push({ name: "소수계승 소수", term: "factorial_primorial_prime", highlight: true, formula: `${sp}# − 1 = ${nDisp} ∈ ℙ` });
            break;
          }
          if (pm - 1n > n) break;
        }
      }

      // 윌슨 소수 & 비퍼리히 소수
      let wilson = n === 5n || n === 13n || n === 563n;
      if (!wilson) {
        let product = 1n, k = 2n;
        for (; k < n && allowWork("윌슨 소수 직접 검사"); k++) product = product * k % (n * n);
        wilson = k === n && product === n * n - 1n;
      }
      if (wilson) {
        groups.primeTraits.push({
          name: "윌슨 소수",
          term: "wilson_wieferich",
          highlight: true,
          formula: `(${nDisp} − 1)! ≡ −1 (mod ${nDisp}^2)`
        });
      }
      if (n > 2n && modPow(2n, n - 1n, n * n) === 1n) {
        groups.primeTraits.push({
          name: "비퍼리히 소수",
          term: "wilson_wieferich",
          highlight: true,
          formula: `2^(${nDisp} − 1) ≡ 1 (mod ${nDisp}^2)`
        });
      }

      // 프로트 소수 (k * 2^m + 1, k odd, k < 2^m)
      if (n >= 3n) {
        let kPart = n - 1n;
        let mExp = 0;
        while ((kPart & 1n) === 0n) { kPart >>= 1n; mExp++; }
        if (mExp >= 1 && kPart < (1n << BigInt(mExp))) {
          groups.primeTraits.push({
            name: "프로트 소수",
            term: "proth_cullen_woodall",
            formula: `${fmtBig(kPart, 12)} × 2^${mExp} + 1 = ${nDisp}  (${fmtBig(kPart, 10)} < 2^${mExp})`
          });
        }
      }
    }

    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    // 직사각수: 4n + 1 = (2k + 1)^2 (k >= 0).
    if (!isNeg && isPerfectSquare(4n * n + 1n)) {
      const k = (isqrt(4n * n + 1n) - 1n) / 2n;
      groups.algebraic.push({ name: "직사각수", term: "pronic", formula: `${fmtBig(k)} × ${fmtBig(k + 1n)} = ${nDisp}` });
    }

    // x >= y >= 2 이면 2^x <= n. 이 상한 안의 모든 쌍을 정확히 탐색한다.
    if (isPos && n >= 8n) {
      const pair = await findLeylandPair(n);
      if (pair) groups.algebraic.push({ name: "릴랜드 수", term: "leyland", highlight: true, formula: `${pair.x}^${pair.y} + ${pair.y}^${pair.x} = ${nDisp}` });
    }

    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    // 입력 n은 거듭제곱의 값이 아니라 지수이다. 십진 전개를 직접 검사한다.
    if (!isNeg && allowMemory("묵시록 거듭제곱수", n * 2n + 64n)) {
      const power = (1n << n).toString();
      const at = power.indexOf("666");
      if (at !== -1) {
        const excerpt = power.slice(Math.max(0, at - 6), at + 9);
        groups.algebraic.push({ name: "묵시록 거듭제곱수", term: "apocalyptic", highlight: true, formula: `2^${nDisp}의 십진 전개에 666 포함: ${at > 6 ? "…" : ""}${excerpt}${at + 9 < power.length ? "…" : ""}` });
      }
    }

    if (!isNeg) {
      const rotation = { "0": "0", "1": "1", "8": "8", "6": "9", "9": "6" };
      const rotated = absStr.split("").reverse().map(d => rotation[d] || "?").join("");
      if (rotated === absStr) {
        groups.digits.push({ name: "점대칭수", term: "strobogrammatic", formula: `rot_180(${nDisp}) = ${nDisp}` });
      }
      if (modPow(n, 3n, 10n ** BigInt(len)) === n) {
        groups.digits.push({ name: "삼형수", term: "trimorphic", formula: `${nDisp}^3 ≡ ${nDisp} (mod 10^${len})` });
      }
      const ones = BigInt(binStr.split("1").length - 1);
      if (isProbablePrime(ones)) {
        groups.digits.push({
          name: "유해수",
          term: "pernicious",
          formula: `s_2(${nDisp}) = ${ones} ∈ ℙ`,
          displayExplanation: "s₂(n)은 n을 이진법으로 나타냈을 때 1의 개수(2진 자릿수 합)입니다."
        });
      }
    }

    // 3) 거듭제곱·도형수·수열 성질 + 수식
    if (!isNeg && isPerfectSquare(absN)) {
      const rt = isqrt(absN);
      groups.algebraic.push({
        name: "완전제곱수",
        term: "powers",
        highlight: absN > 1n,
        formula: `${fmtBig(rt, 18)}^2 = ${nDisp}`
      });
    }
    if (absN === 0n || absN === 1n || iroot(absN, 3).exact) {
      const rt = absN <= 1n ? absN : iroot(absN, 3).root;
      const baseDisp = isNeg && rt > 0n ? `(−${fmtBig(rt, 16)})` : fmtBig(rt, 16);
      groups.algebraic.push({
        name: "완전세제곱수",
        term: "powers",
        highlight: absN > 1n,
        formula: `${baseDisp}^3 = ${nDisp}`
      });
    }
    if (absN > 1n) {
      const maxK = binStr.length;
      for (let k = maxK; k >= 4 && allowWork("완전 거듭제곱 판정"); k--) {
        if (isNeg && k % 2 === 0) continue;
        const rt = iroot(absN, k);
        if (rt.exact && rt.root > 1n) {
          const baseDisp = isNeg ? `(−${fmtBig(rt.root, 14)})` : fmtBig(rt.root, 14);
          groups.algebraic.push({
            name: `완전 ${k}제곱수`,
            term: "powers",
            highlight: true,
            formula: `${baseDisp}^${k} = ${nDisp}`
          });
          break;
        }
      }
    }

    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    // 두 양의 세제곱수의 합 / 택시수
    if (isPos && n >= 2n) {
      const pairs = [];
      let a = 1n;
      while (allowWork("두 세제곱수 합 탐색", 2000)) {
        const a3 = a * a * a;
        if (a3 * 2n > n) break;
        const rem = n - a3;
        let b = iroot(rem, 3).root;
        if (b < 1n) b = 1n;
        while ((b + 1n) ** 3n <= rem) b += 1n;
        while (b ** 3n > rem) b -= 1n;
        if (b >= a && b * b * b === rem) pairs.push(`${fmtBig(a)}^3 + ${fmtBig(b)}^3`);
        a += 1n;
      }
      if (pairs.length > 0) {
        const eq = `${pairs.join(" = ")} = ${nDisp}`;
        if (n === 1729n) {
          groups.algebraic.push({ name: "하디–라마누잔 택시수", term: "sum_of_cubes", highlight: true, formula: eq });
        } else if (pairs.length >= 2) {
          groups.algebraic.push({ name: "택시형 다중 세제곱 합 수", term: "sum_of_cubes", highlight: true, formula: eq });
        } else {
          groups.algebraic.push({ name: "두 양의 세제곱수의 합인 수", term: "sum_of_cubes", formula: eq });
        }
      }
    }

    // 다각수
    if (isPos) {
      const triVal = 8n * n + 1n;
      if (isPerfectSquare(triVal)) {
        const m = isqrt(triVal);
        if ((m - 1n) % 2n === 0n) {
          const k = (m - 1n) / 2n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "삼각수",
            term: "polygonal",
            formula: `T_${k.toString().length <= 8 ? k : "k"} = (${kStr} × ${fmtBig(k + 1n, 12)}) ÷ 2 = ${nDisp}`
          });
        }
        if ((m + 1n) % 4n === 0n) {
          const k = (m + 1n) / 4n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "육각수",
            term: "polygonal",
            formula: `H_${k.toString().length <= 8 ? k : "k"} = ${kStr} × (2×${kStr} − 1) = ${nDisp}`
          });
        }
      }
      const pentVal = 24n * n + 1n;
      if (isPerfectSquare(pentVal)) {
        const m = isqrt(pentVal);
        if ((m + 1n) % 6n === 0n) {
          const k = (m + 1n) / 6n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "오각수",
            term: "polygonal",
            formula: `${kStr} × (3×${kStr} − 1) ÷ 2 = ${nDisp}`
          });
        }
      }
      // 중심삼각수: (3k^2 - 3k + 2)/2 = n <=> 24n - 15 = m^2 & (m + 3) % 6 === 0
      const ctVal = 24n * n - 15n;
      if (ctVal > 0n && isPerfectSquare(ctVal)) {
        const m = isqrt(ctVal);
        if ((m + 3n) % 6n === 0n) {
          const k = (m + 3n) / 6n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "중심삼각수",
            term: "polygonal",
            formula: `(3 × ${kStr}^2 − 3 × ${kStr} + 2) ÷ 2 = ${nDisp}`
          });
        }
      }

      // 중심사각수: k^2 + (k - 1)^2 = n <=> 2n - 1 = m^2 (m odd)
      const csVal = 2n * n - 1n;
      if (csVal > 0n && isPerfectSquare(csVal)) {
        const m = isqrt(csVal);
        if ((m & 1n) === 1n) {
          const k = (m + 1n) / 2n;
          const kStr = fmtBig(k, 12);
          const km1Str = fmtBig(k - 1n, 12);
          groups.algebraic.push({
            name: "중심사각수",
            term: "polygonal",
            formula: `${kStr}^2 + ${km1Str}^2 = ${nDisp}`
          });
        }
      }

      // 중심오각수: (5k^2 - 5k + 2)/2 = n <=> 40n - 15 = m^2 & (m + 5) % 10 === 0
      const cpVal = 40n * n - 15n;
      if (cpVal > 0n && isPerfectSquare(cpVal)) {
        const m = isqrt(cpVal);
        if ((m + 5n) % 10n === 0n) {
          const k = (m + 5n) / 10n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "중심오각수",
            term: "polygonal",
            formula: `(5 × ${kStr}^2 − 5 × ${kStr} + 2) ÷ 2 = ${nDisp}`
          });
        }
      }

      if ((4n * n - 1n) % 3n === 0n) {
        const chVal = (4n * n - 1n) / 3n;
        if (isPerfectSquare(chVal)) {
          const m = isqrt(chVal);
          if ((m + 1n) % 2n === 0n) {
            const k = (m + 1n) / 2n;
            const kStr = fmtBig(k, 12);
            groups.algebraic.push({
              name: "중심육각수",
              term: "polygonal",
              formula: `3 × ${kStr} × (${kStr} − 1) + 1 = ${nDisp}`
            });
          }
        }
      }

      // 칠각수: k(5k - 3)/2 = n <=> 40n + 9 = m^2 & (m + 3) % 10 === 0
      const heptVal = 40n * n + 9n;
      if (isPerfectSquare(heptVal)) {
        const m = isqrt(heptVal);
        if ((m + 3n) % 10n === 0n) {
          const k = (m + 3n) / 10n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "칠각수",
            term: "spatial_figurate",
            formula: `${kStr} × (5×${kStr} − 3) ÷ 2 = ${nDisp}`
          });
        }
      }

      // 팔각수: k(3k - 2) = n <=> 3n + 1 = m^2 & (m + 1) % 3 === 0
      const octVal = 3n * n + 1n;
      if (isPerfectSquare(octVal)) {
        const m = isqrt(octVal);
        if ((m + 1n) % 3n === 0n) {
          const k = (m + 1n) / 3n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "팔각수",
            term: "spatial_figurate",
            formula: `${kStr} × (3×${kStr} − 2) = ${nDisp}`
          });
        }
      }

      // 구각수: k(7k - 5)/2 = n <=> 56n + 25 = m^2 & (m + 5) % 14 === 0
      const nonaVal = 56n * n + 25n;
      if (isPerfectSquare(nonaVal)) {
        const m = isqrt(nonaVal);
        if ((m + 5n) % 14n === 0n) {
          const k = (m + 5n) / 14n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "구각수",
            term: "spatial_figurate",
            formula: `${kStr} × (7×${kStr} − 5) ÷ 2 = ${nDisp}`
          });
        }
      }

      // 십각수: 4k^2 - 3k = n <=> 16n + 9 = m^2 & (m + 3) % 8 === 0
      const decaVal = 16n * n + 9n;
      if (isPerfectSquare(decaVal)) {
        const m = isqrt(decaVal);
        if ((m + 3n) % 8n === 0n) {
          const k = (m + 3n) / 8n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "십각수",
            term: "spatial_figurate",
            formula: `4 × ${kStr}^2 − 3 × ${kStr} = ${nDisp}`
          });
        }
      }

      // 제곱삼각수: 완전제곱수이면서 삼각수
      if (isPerfectSquare(n) && isPerfectSquare(8n * n + 1n)) {
        const sq = isqrt(n);
        const triK = (isqrt(8n * n + 1n) - 1n) / 2n;
        groups.algebraic.push({
          name: "제곱삼각수",
          term: "polygonal",
          highlight: n > 1n,
          formula: `${fmtBig(sq, 12)}^2 = T_${fmtBig(triK, 12)} = ${nDisp}`
        });
      }

      // 이진 탐색 헬퍼 (단조 증가 다항식 f(k) = n)
      const findPolyK = (fn) => {
        let lo = 1n, hi = 1n;
        while (fn(hi) < n) hi <<= 1n;
        while (lo <= hi) {
          const mid = (lo + hi) >> 1n;
          const v = fn(mid);
          if (v === n) return mid;
          if (v < n) lo = mid + 1n;
          else hi = mid - 1n;
        }
        return null;
      };

      // 오각뿔수: k^2(k + 1)/2
      const ppK = findPolyK(k => (k * k * (k + 1n)) / 2n);
      if (ppK !== null) {
        const kStr = fmtBig(ppK, 12);
        groups.algebraic.push({
          name: "오각뿔수",
          term: "spatial_figurate",
          formula: `${kStr}^2 × (${kStr} + 1) ÷ 2 = ${nDisp}`
        });
      }

      // 육각뿔수: k(k + 1)(4k - 1)/6
      const hpK = findPolyK(k => (k * (k + 1n) * (4n * k - 1n)) / 6n);
      if (hpK !== null) {
        const kStr = fmtBig(hpK, 12);
        groups.algebraic.push({
          name: "육각뿔수",
          term: "spatial_figurate",
          formula: `${kStr} × (${kStr} + 1) × (4×${kStr} − 1) ÷ 6 = ${nDisp}`
        });
      }

      // 십이면체수: k(3k - 1)(3k - 2)/2
      const dodecK = findPolyK(k => (k * (3n * k - 1n) * (3n * k - 2n)) / 2n);
      if (dodecK !== null) {
        const kStr = fmtBig(dodecK, 12);
        groups.algebraic.push({
          name: "십이면체수",
          term: "platonic_figurate",
          highlight: n > 1n,
          formula: `${kStr} × (3×${kStr} − 1) × (3×${kStr} − 2) ÷ 2 = ${nDisp}`
        });
      }

      // 이십면체수: k(5k^2 - 5k + 2)/2
      const icosK = findPolyK(k => (k * (5n * k * k - 5n * k + 2n)) / 2n);
      if (icosK !== null) {
        const kStr = fmtBig(icosK, 12);
        groups.algebraic.push({
          name: "이십면체수",
          term: "platonic_figurate",
          highlight: n > 1n,
          formula: `${kStr} × (5×${kStr}^2 − 5×${kStr} + 2) ÷ 2 = ${nDisp}`
        });
      }

      // 타비트 수: 3·2^k − 1
      if ((n + 1n) % 3n === 0n) {
        const q = (n + 1n) / 3n;
        if (q >= 1n && (q & (q - 1n)) === 0n) {
          const k = q.toString(2).length - 1;
          groups.algebraic.push({
            name: "타비트 수",
            term: "thabit_number",
            formula: `3 × 2^${k} − 1 = ${nDisp}`
          });
        }
      }

      // 페린 수: P(0)=3, P(1)=0, P(2)=2, P(k)=P(k-2)+P(k-3)
      {
        let p0 = 3n, p1 = 0n, p2 = 2n;
        if (n === 3n) {
          groups.algebraic.push({ name: "페린 수", term: "perrin_euler", formula: `P_0 = 3` });
        } else if (n === 2n) {
          groups.algebraic.push({ name: "페린 수", term: "perrin_euler", formula: `P_2 = 2` });
        } else {
          for (let idx = 3; allowWork("페린 수 탐색"); idx++) {
            const p3 = p0 + p1;
            if (p3 === n) {
              groups.algebraic.push({ name: "페린 수", term: "perrin_euler", formula: `P_${idx} = P_${idx - 2} + P_${idx - 3} = ${nDisp}` });
              break;
            }
            if (p3 > n) break;
            p0 = p1; p1 = p2; p2 = p3;
          }
        }
      }

      // 오일러 지그재그 수 (A000111: 1, 1, 1, 2, 5, 16, 61, 272, 1385...)
      {
        if (n === 1n) {
          groups.algebraic.push({ name: "오일러 지그재그 수", term: "perrin_euler", formula: `E_0 = E_1 = E_2 = 1` });
        } else {
          let row = [1n];
          for (let k = 1; allowWork("오일러 지그재그 수 탐색"); k++) {
            const next = new Array(k + 1);
            next[0] = 0n;
            for (let j = 1; j <= k; j++) next[j] = next[j - 1] + row[k - j];
            const val = next[k];
            if (val === n) {
              groups.algebraic.push({ name: "오일러 지그재그 수", term: "perrin_euler", highlight: true, formula: `A_${k} = ${nDisp}` });
              break;
            }
            if (val > n) break;
            row = next;
          }
        }
      }

      // 오각삼각수: 삼각수이면서 오각수
      if (isPerfectSquare(8n * n + 1n) && isPerfectSquare(24n * n + 1n)) {
        const pm = isqrt(24n * n + 1n);
        if ((pm + 1n) % 6n === 0n) {
          const triK = (isqrt(8n * n + 1n) - 1n) / 2n;
          const pentK = (pm + 1n) / 6n;
          groups.algebraic.push({
            name: "오각삼각수",
            term: "polygonal",
            highlight: n > 1n,
            formula: `T_${fmtBig(triK, 12)} = P_${fmtBig(pentK, 12)} = ${nDisp}`
          });
        }
      }

      // 프로트 수: k·2^m + 1 (k 홀수, 2^m > k)
      if (n >= 3n && (n & 1n) === 1n) {
        let rem = n - 1n, mPow = 0;
        while ((rem & 1n) === 0n) { rem >>= 1n; mPow++; }
        if (mPow >= 1 && (1n << BigInt(mPow)) > rem) {
          groups.algebraic.push({
            name: "프로트 수",
            term: "proth_number",
            formula: `${fmtBig(rem, 12)} × 2^${mPow} + 1 = ${nDisp}  (2^${mPow} > ${fmtBig(rem, 12)})`
          });
        }
      }

      // 실베스터 수: a_0 = 2, a_{k+1} = a_k^2 - a_k + 1
      {
        let sv = 2n;
        for (let idx = 0; sv <= n && allowWork("실베스터 수 탐색"); idx++) {
          if (sv === n) {
            groups.algebraic.push({
              name: "실베스터 수",
              term: "sylvester_catalan",
              highlight: true,
              formula: `a_${idx} = ${nDisp}`
            });
            break;
          }
          sv = sv * sv - sv + 1n;
        }
      }

      // 카탈랑–메르센 수: c_0 = 2, c_{k+1} = 2^{c_k} - 1
      {
        const cmVals = [2n, 3n, 7n, 127n, (1n << 127n) - 1n];
        const cmIdx = cmVals.indexOf(n);
        if (cmIdx !== -1) {
          groups.algebraic.push({
            name: "카탈랑–메르센 수",
            term: "sylvester_catalan",
            highlight: true,
            formula: cmIdx === 0 ? `c_0 = 2` : `c_${cmIdx} = 2^(c_${cmIdx - 1}) − 1 = ${nDisp}`
          });
        }
      }

      // 나라야나 소 수열: a_0=a_1=a_2=1, a_k = a_{k-1} + a_{k-3}
      if (n === 1n) {
        groups.algebraic.push({ name: "나라야나 소 수열", term: "narayana_tetranacci", formula: `a_0 = a_1 = a_2 = 1` });
      } else {
        let a0 = 1n, a1 = 1n, a2 = 1n;
        for (let idx = 3; allowWork("나라야나 소 수열 탐색"); idx++) {
          const a3 = a2 + a0;
          if (a3 === n) {
            groups.algebraic.push({ name: "나라야나 소 수열", term: "narayana_tetranacci", formula: `a_${idx} = a_${idx - 1} + a_${idx - 3} = ${nDisp}` });
            break;
          }
          if (a3 > n) break;
          a0 = a1; a1 = a2; a2 = a3;
        }
      }

      // 테트라나치 수: 1, 1, 2, 4, 8, 15, 29, 56...
      if (n === 1n) {
        groups.algebraic.push({ name: "테트라나치 수", term: "narayana_tetranacci", formula: `T_3 = T_4 = 1` });
      } else {
        let t0 = 0n, t1 = 0n, t2 = 1n, t3 = 1n;
        for (let idx = 5; allowWork("테트라나치 수 탐색"); idx++) {
          const t4 = t0 + t1 + t2 + t3;
          if (t4 === n) {
            groups.algebraic.push({ name: "테트라나치 수", term: "narayana_tetranacci", formula: `T_${idx} = ${nDisp}` });
            break;
          }
          if (t4 > n) break;
          t0 = t1; t1 = t2; t2 = t3; t3 = t4;
        }
      }

      // 모저의 원 분할 수: C(k,4) + C(k,2) + 1
      const moserK = findPolyK(k => (k * (k - 1n) * (k - 2n) * (k - 3n)) / 24n + (k * (k - 1n)) / 2n + 1n);
      if (moserK !== null) {
        const kStr = fmtBig(moserK, 12);
        groups.algebraic.push({
          name: "모저의 원 분할 수",
          term: "moser_circle",
          formula: `C(${kStr}, 4) + C(${kStr}, 2) + 1 = ${nDisp}`
        });
      }

      // 마르코프 수: x^2 + y^2 + z^2 = 3xyz
      if (n === 1n || n === 2n) {
        groups.algebraic.push({ name: "마르코프 수", term: "markov_number", highlight: true, formula: n === 1n ? `1^2 + 1^2 + 1^2 = 3·1·1·1` : `1^2 + 1^2 + 2^2 = 3·1·1·2` });
      } else {
        const mStack = [[1n, 2n, 5n]];
        let mTriple = null;
        while (mStack.length > 0 && allowWork("마르코프 수 탐색")) {
          const [x, y, z] = mStack.pop();
          if (z === n) { mTriple = [x, y, z]; break; }
          if (z > n) continue;
          const z1 = 3n * x * z - y;
          const z2 = 3n * y * z - x;
          if (z1 <= n) mStack.push([x, z, z1]);
          if (z2 <= n) mStack.push([y, z, z2]);
        }
        if (mTriple) {
          const [mx, my, mz] = mTriple;
          groups.algebraic.push({
            name: "마르코프 수",
            term: "markov_number",
            highlight: true,
            formula: `${fmtBig(mx, 10)}^2 + ${fmtBig(my, 10)}^2 + ${fmtBig(mz, 10)}^2 = 3·${fmtBig(mx, 10)}·${fmtBig(my, 10)}·${fmtBig(mz, 10)}`
          });
        }
      }

      // 별수 (중심십이각수): 6k(k - 1) + 1 = n <=> 24n + 12 = m^2 & (m + 6) % 12 === 0
      const starVal = 24n * n + 12n;
      if (isPerfectSquare(starVal)) {
        const m = isqrt(starVal);
        if ((m + 6n) % 12n === 0n) {
          const k = (m + 6n) / 12n;
          const kStr = fmtBig(k, 12);
          groups.algebraic.push({
            name: "별수 (육각성수)",
            term: "spatial_figurate",
            highlight: n > 1n,
            formula: `6 × ${kStr} × (${kStr} − 1) + 1 = ${nDisp}`
          });
        }
      }

      // 입체 도형수: 사면체수 k(k+1)(k+2)/6, 사각뿔수 k(k+1)(2k+1)/6, 팔면체수 k(2k^2+1)/3
      {
        const rtTet = iroot(6n * n, 3).root;
        for (let k = rtTet > 2n ? rtTet - 2n : 1n; k <= rtTet + 2n; k++) {
          if (k * (k + 1n) * (k + 2n) === 6n * n) {
            const kStr = fmtBig(k, 10);
            groups.algebraic.push({
              name: "사면체수 (삼각뿔수)",
              term: "spatial_figurate",
              highlight: n > 1n,
              formula: `(${kStr} × ${fmtBig(k + 1n, 10)} × ${fmtBig(k + 2n, 10)}) ÷ 6 = ${nDisp}`
            });
            break;
          }
        }

        const rtPyr = iroot(3n * n, 3).root;
        for (let k = rtPyr > 2n ? rtPyr - 2n : 1n; k <= rtPyr + 2n; k++) {
          if (k * (k + 1n) * (2n * k + 1n) === 6n * n) {
            const kStr = fmtBig(k, 10);
            groups.algebraic.push({
              name: "사각뿔수",
              term: "spatial_figurate",
              highlight: n > 1n,
              formula: `1^2 + … + ${kStr}^2 = ${nDisp}`
            });
            break;
          }
        }

        const rtOcta = iroot((3n * n) / 2n || 1n, 3).root;
        for (let k = rtOcta > 2n ? rtOcta - 2n : 1n; k <= rtOcta + 2n; k++) {
          if (k * (2n * k * k + 1n) === 3n * n) {
            const kStr = fmtBig(k, 10);
            groups.algebraic.push({
              name: "팔면체수",
              term: "spatial_figurate",
              highlight: n > 1n,
              formula: `${kStr} × (2×${kStr}^2 + 1) ÷ 3 = ${nDisp}`
            });
            break;
          }
        }
      }
    }

    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    // 주요 수열
    if (!isNeg) {
      if (n === 0n) {
        groups.algebraic.push({ name: "피보나치 수", term: "sequences_classic", formula: `F_0 = 0` });
        groups.algebraic.push({ name: "펠 수", term: "sequences_classic", formula: `P_0 = 0` });
      } else {
        if ((n & (n - 1n)) === 0n) {
          const exp = binStr.length - 1;
          groups.algebraic.push({ name: "2의 거듭제곱수", term: "mersenne_fermat", highlight: true, formula: `2^${exp} = ${nDisp}` });
        }
        if (((n + 1n) & n) === 0n) {
          const exp = (n + 1n).toString(2).length - 1;
          groups.algebraic.push({ name: "메르센 수", term: "mersenne_fermat", highlight: true, formula: `M_${exp} = 2^${exp} − 1 = ${nDisp}` });
        }
        if (n >= 3n) {
          const m = n - 1n;
          if ((m & (m - 1n)) === 0n) {
            const exp = m.toString(2).length - 1;
            if (exp > 0 && (exp & (exp - 1)) === 0) {
              const k = Math.log2(exp);
              groups.algebraic.push({ name: "페르마 수", term: "mersenne_fermat", highlight: true, formula: `F_${k} = 2^(2^${k}) + 1 = ${nDisp}` });
            }
          }
        }

        if (true) {
          if (isPerfectSquare(5n * n * n + 4n) || (5n * n * n >= 4n && isPerfectSquare(5n * n * n - 4n))) {
            if (n === 1n) {
              groups.algebraic.push({ name: "피보나치 수", term: "sequences_classic", formula: `F_1 = F_2 = 1` });
            } else {
              let a = 0n, b = 1n, idx = 1;
              while (b < n && allowWork("수열 항 탐색")) { [a, b] = [b, a + b]; idx++; }
              const prev2 = b - a;
              const eq = b === n ? `F_${idx} = ${fmtBig(prev2, 12)} + ${fmtBig(a, 12)} = ${nDisp}` : `5n^2 ± 4 = □^2`;
              groups.algebraic.push({ name: "피보나치 수", term: "sequences_classic", highlight: true, formula: eq });
            }
          }

          if (isPerfectSquare(5n * n * n + 20n) || (5n * n * n >= 20n && isPerfectSquare(5n * n * n - 20n))) {
            if (n === 2n) {
              groups.algebraic.push({ name: "루카스 수", term: "sequences_classic", formula: `L_0 = 2` });
            } else if (n === 1n) {
              groups.algebraic.push({ name: "루카스 수", term: "sequences_classic", formula: `L_1 = 1` });
            } else {
              let a = 2n, b = 1n, idx = 1;
              while (b < n && allowWork("수열 항 탐색")) { [a, b] = [b, a + b]; idx++; }
              if (b === n) {
                const prev2 = b - a;
                groups.algebraic.push({
                  name: "루카스 수",
                  term: "sequences_classic",
                  highlight: true,
                  formula: `L_${idx} = ${fmtBig(prev2, 12)} + ${fmtBig(a, 12)} = ${nDisp}`
                });
              }
            }
          }

          // 계승수
          let fact = 1n;
          for (let k = 1n; allowWork("계승·수열 판정"); k++) {
            fact *= k;
            if (fact === n) {
              const chain = n === 1n
                ? `0! = 1! = 1`
                : k <= 5n
                  ? `${k}! = ${Array.from({ length: Number(k) }, (_, i) => i + 1).join(" × ")} = ${nDisp}`
                  : `${k}! = 1 × 2 × … × ${k} = ${nDisp}`;
              groups.algebraic.push({ name: "계승수 (팩토리얼 수)", term: "sequences_classic", highlight: true, formula: chain });
              break;
            }
            if (fact > n) break;
          }

          // 카탈랑 수
          let cat = 1n;
          for (let k = 1n; allowWork("계승·수열 판정"); k++) {
            cat = (cat * 2n * (2n * k - 1n)) / (k + 1n);
            if (cat === n) {
              const eq = n === 1n ? `C_0 = C_1 = 1` : `C_${k} = ${2n * k}! ÷ (${k + 1n}! × ${k}!) = ${nDisp}`;
              groups.algebraic.push({ name: "카탈랑 수", term: "sequences_classic", highlight: true, formula: eq });
              break;
            }
            if (cat > n) break;
          }

          // 펠 수
          if (n === 1n) {
            groups.algebraic.push({ name: "펠 수", term: "sequences_classic", formula: `P_1 = 1` });
          } else {
            let p0 = 0n, p1 = 1n, pIdx = 1;
            while (p1 < n && allowWork("펠 수 탐색")) { [p0, p1] = [p1, 2n * p1 + p0]; pIdx++; }
            if (p1 === n) {
              const prev0 = p1 - 2n * p0;
              groups.algebraic.push({
                name: "펠 수",
                term: "sequences_classic",
                formula: `P_${pIdx} = 2×${fmtBig(p0, 12)} + ${fmtBig(prev0, 12)} = ${nDisp}`
              });
            }
          }

          // 모츠킨 수
          if (n === 1n) {
            groups.algebraic.push({ name: "모츠킨 수", term: "sequences_classic", formula: `M_0 = M_1 = 1` });
          } else {
            let mPrev = 1n, mCur = 1n;
            for (let k = 2n; allowWork("계승·수열 판정"); k++) {
              const mNext = ((2n * k + 1n) * mCur + (3n * k - 3n) * mPrev) / (k + 2n);
              mPrev = mCur; mCur = mNext;
              if (mCur === n) {
                groups.algebraic.push({ name: "모츠킨 수", term: "sequences_classic", formula: `M_${k} = ${nDisp}` });
                break;
              }
              if (mCur > n) break;
            }
          }

          // 벨 수
          if (true) {
            if (n === 1n) {
              groups.algebraic.push({ name: "벨 수", term: "sequences_classic", formula: `B_0 = B_1 = 1` });
            } else {
              let row = [1n];
              for (let k = 1; allowWork("벨 수 탐색"); k++) {
                const nextRow = [row[row.length - 1]];
                for (let j = 0; j < row.length; j++) nextRow.push(nextRow[j] + row[j]);
                row = nextRow;
                if (row[0] === n) {
                  groups.algebraic.push({ name: "벨 수", term: "sequences_classic", highlight: true, formula: `B_${k} = ${nDisp}` });
                  break;
                }
                if (row[0] > n) break;
              }
            }
          }

          // 소수계승수
          let primorial = 1n;
          const usedP = [];
          for (const sp of [2n, 3n, ...getTrialPrimes()]) {
            primorial *= sp;
            usedP.push(sp.toString());
            if (primorial === n) {
              const prodTxt = usedP.length <= 6 ? usedP.join(" × ") : `2 × 3 × … × ${sp}`;
              groups.algebraic.push({
                name: "소수계승수",
                term: "sequences_classic",
                highlight: true,
                formula: `${sp}# = ${prodTxt} = ${nDisp}`
              });
              break;
            }
            if (primorial > n) break;
          }

          // 쿨렌 수 (k * 2^k + 1) & 우달 수 (k * 2^k - 1)
          for (let k = 1n; allowWork("계승·수열 판정"); k++) {
            const kPow = k * (1n << k);
            if (kPow - 1n > n && kPow + 1n > n) break;
            if (kPow + 1n === n) {
              groups.algebraic.push({
                name: isPrimeAbs ? "쿨렌 소수" : "쿨렌 수",
                term: "proth_cullen_woodall",
                highlight: true,
                formula: `C_${k} = ${k} × 2^${k} + 1 = ${nDisp}`
              });
            }
            if (kPow - 1n === n) {
              groups.algebraic.push({
                name: isPrimeAbs ? "우달 소수" : "우달 수",
                term: "proth_cullen_woodall",
                highlight: n > 1n,
                formula: `W_${k} = ${k} × 2^${k} − 1 = ${nDisp}`
              });
            }
          }

          // 트리보나치 수 (0, 1, 1, 2, 4, 7, 13, 24, 44, 81...)
          if (n === 1n) {
            groups.algebraic.push({ name: "트리보나치 수", term: "extended_sequences", formula: `T_1 = T_2 = 1` });
          } else {
            let t0 = 0n, t1 = 1n, t2 = 1n, tIdx = 2;
            while (t2 < n && allowWork("트리보나치 수 탐색")) {
              [t0, t1, t2] = [t1, t2, t0 + t1 + t2];
              tIdx++;
            }
            if (t2 === n) {
              const prev0 = t2 - t1 - t0;
              groups.algebraic.push({
                name: "트리보나치 수",
                term: "extended_sequences",
                highlight: true,
                formula: `T_${tIdx} = ${fmtBig(prev0, 10)} + ${fmtBig(t0, 10)} + ${fmtBig(t1, 10)} = ${nDisp}`
              });
            }
          }

          // 파도반 수 (1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16, 21, 28...)
          if (n === 1n) {
            groups.algebraic.push({ name: "파도반 수", term: "extended_sequences", formula: `Pad_0 = 1` });
          } else {
            let a0 = 1n, a1 = 1n, a2 = 1n, pIdx = 2;
            while (a2 < n && allowWork("파도반 수 탐색")) {
              [a0, a1, a2] = [a1, a2, a0 + a1];
              pIdx++;
            }
            if (a2 === n) {
              const prev0 = a2 - a0;
              groups.algebraic.push({
                name: "파도반 수",
                term: "extended_sequences",
                formula: `Pad_${pIdx} = ${fmtBig(prev0, 10)} + ${fmtBig(a0, 10)} = ${nDisp}`
              });
            }
          }

          // 교란순열 수 (!k: 1, 0, 1, 2, 9, 44, 265, 1854...)
          if (n === 1n) {
            groups.algebraic.push({ name: "교란순열 수", term: "extended_sequences", formula: `!0 = !2 = 1` });
          } else {
            let der = 1n; // !2 = 1
            for (let k = 3n; allowWork("계승·수열 판정"); k++) {
              der = k * der + (k % 2n === 0n ? 1n : -1n);
              if (der === n) {
                groups.algebraic.push({
                  name: "교란순열 수",
                  term: "extended_sequences",
                  highlight: true,
                  formula: `!${k} = ${k} × !${k - 1n} ${k % 2n === 0n ? "+ 1" : "− 1"} = ${nDisp}`
                });
                break;
              }
              if (der > n) break;
            }
          }

          // 이중계승 (k!!, k >= 4), 초계승 (∏ i!), 과잉계승 (∏ i^i)
          if (n >= 3n) {
            // 홀수 이중계승: 1 * 3 * 5 * ...
            let dfOdd = 1n;
            for (let k = 3n; allowWork("계승·수열 판정", 500); k += 2n) {
              dfOdd *= k;
              if (dfOdd === n && k >= 5n) {
                groups.algebraic.push({
                  name: "이중계승수",
                  term: "extended_sequences",
                  highlight: true,
                  formula: `${k}!! = 1 × 3 × … × ${k} = ${nDisp}`
                });
                break;
              }
              if (dfOdd > n) break;
            }
            // 짝수 이중계승: 2 * 4 * 6 * ...
            let dfEven = 2n;
            for (let k = 4n; allowWork("계승·수열 판정", 500); k += 2n) {
              dfEven *= k;
              if (dfEven === n) {
                groups.algebraic.push({
                  name: "이중계승수",
                  term: "extended_sequences",
                  highlight: true,
                  formula: `${k}!! = 2 × 4 × … × ${k} = ${nDisp}`
                });
                break;
              }
              if (dfEven > n) break;
            }

            // 초계승 (1! * 2! * ... * k!, k >= 3)
            let curF = 2n, sfVal = 2n;
            for (let k = 3n; allowWork("계승·수열 판정"); k++) {
              curF *= k;
              sfVal *= curF;
              if (sfVal === n) {
                groups.algebraic.push({
                  name: "초계승수",
                  term: "extended_sequences",
                  highlight: true,
                  formula: `1! × 2! × … × ${k}! = ${nDisp}`
                });
                break;
              }
              if (sfVal > n) break;
            }

            // 과잉계승 (1^1 * 2^2 * ... * k^k, k >= 2)
            let hfVal = 1n;
            for (let k = 2n; allowWork("계승·수열 판정"); k++) {
              hfVal *= k ** k;
              if (hfVal === n) {
                groups.algebraic.push({
                  name: "과잉계승수",
                  term: "extended_sequences",
                  highlight: true,
                  formula: `1^1 × 2^2${k > 2n ? ` × … × ${k}^${k}` : ""} = ${nDisp}`
                });
                break;
              }
              if (hfVal > n) break;
            }
          }

          // 게으른 케이터러 수 (중심다각수: k(k+1)/2 + 1 = n)
          {
            const lcVal = 8n * (n - 1n) + 1n;
            if (lcVal >= 1n && isPerfectSquare(lcVal)) {
              const m = isqrt(lcVal);
              if ((m - 1n) % 2n === 0n) {
                const k = (m - 1n) / 2n;
                const kStr = fmtBig(k, 12);
                groups.algebraic.push({
                  name: "게으른 케이터러 수",
                  term: "cake_caterer",
                  formula: `(${kStr} × ${fmtBig(k + 1n, 12)}) ÷ 2 + 1 = ${nDisp}`
                });
              }
            }
          }

          // 케이크 수 ((k^3 + 5k + 6) / 6 = n)
          {
            const rtCk = n >= 2n ? iroot(6n * n, 3).root : 0n;
            for (let k = rtCk > 2n ? rtCk - 2n : 0n; k <= rtCk + 2n; k++) {
              if (k * k * k + 5n * k + 6n === 6n * n) {
                const kStr = fmtBig(k, 10);
                groups.algebraic.push({
                  name: "케이크 수",
                  term: "cake_caterer",
                  formula: `(${kStr}^3 + 5×${kStr} + 6) ÷ 6 = ${nDisp}`
                });
                break;
              }
            }
          }

          // 야콥스탈 수 ((2^k - (-1)^k) / 3 = n)
          {
            const c1 = 3n * n + 1n; // k 짝수: 2^k = 3n + 1
            const c2 = 3n * n - 1n; // k 홀수: 2^k = 3n - 1
            if ((c1 & (c1 - 1n)) === 0n) {
              const k = c1.toString(2).length - 1;
              if (k % 2 === 0) {
                groups.algebraic.push({
                  name: "야콥스탈 수",
                  term: "jacobsthal_schroder",
                  formula: `J_${k} = (2^${k} − 1) ÷ 3 = ${nDisp}`
                });
              }
            } else if (c2 > 0n && (c2 & (c2 - 1n)) === 0n) {
              const k = c2.toString(2).length - 1;
              if (k % 2 === 1) {
                groups.algebraic.push({
                  name: "야콥스탈 수",
                  term: "jacobsthal_schroder",
                  formula: `J_${k} = (2^${k} + 1) ÷ 3 = ${nDisp}`
                });
              }
            }
          }

          // 슈뢰더 수 (S_0=1, S_1=2, (k+1)S_k = (6k-3)S_{k-1} - (k-2)S_{k-2})
          if (n === 1n || n === 2n) {
            groups.algebraic.push({
              name: "슈뢰더 수",
              term: "jacobsthal_schroder",
              formula: n === 1n ? `Sch_0 = 1` : `Sch_1 = 2`
            });
          } else if (allowWork("확장 수열 탐색")) {
            let s0 = 1n, s1 = 2n;
            for (let k = 2n; allowWork("계승·수열 판정"); k++) {
              const s2 = ((6n * k - 3n) * s1 - (k - 2n) * s0) / (k + 1n);
              s0 = s1; s1 = s2;
              if (s1 === n) {
                groups.algebraic.push({
                  name: "슈뢰더 수",
                  term: "jacobsthal_schroder",
                  highlight: true,
                  formula: `Sch_${k} = ${nDisp}`
                });
                break;
              }
              if (s1 > n) break;
            }
          }

          // 델라누아 중앙수 (D_0=1, D_1=3, k D_k = 3(2k-1)D_{k-1} - (k-1)D_{k-2})
          if (n === 1n || n === 3n) {
            groups.algebraic.push({
              name: "델라누아 중앙수",
              term: "jacobsthal_schroder",
              formula: n === 1n ? `Del_0 = 1` : `Del_1 = 3`
            });
          } else if (allowWork("확장 수열 탐색")) {
            let d0 = 1n, d1 = 3n;
            for (let k = 2n; allowWork("계승·수열 판정"); k++) {
              const d2 = (3n * (2n * k - 1n) * d1 - (k - 1n) * d0) / k;
              d0 = d1; d1 = d2;
              if (d1 === n) {
                groups.algebraic.push({
                  name: "델라누아 중앙수",
                  term: "jacobsthal_schroder",
                  highlight: true,
                  formula: `Del_${k} = ${nDisp}`
                });
                break;
              }
              if (d1 > n) break;
            }
          }

          // 행운의 수·울람 수: 입력까지 생성, 시간·예상 메모리 예산 적용
          if (allowMemory("행운·울람 수", n * 64n)) {
            const numVal = Number(n);
            if (numVal % 2 === 1) {
              const lMap = getLuckyMap(Math.max(100000, numVal));
              if (lMap && lMap.has(numVal)) {
                groups.algebraic.push({
                  name: "행운의 수",
                  term: "lucky_ulam",
                  formula: `Lucky_${lMap.get(numVal)} = ${nDisp}`
                });
              }
            }
            if (true) {
              const uMap = getUlamMap(Math.max(25000, numVal));
              if (uMap && uMap.has(numVal)) {
                const pair = uMap.get(numVal);
                groups.algebraic.push({
                  name: "울람 수",
                  term: "lucky_ulam",
                  highlight: numVal >= 11,
                  formula: pair ? `${fmtBig(pair[0])} + ${fmtBig(pair[1])} = ${nDisp}  (유일 쌍합)` : `U_${numVal} = ${numVal}`
                });
              }
            }
          }
        }
      }
    }

    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    // 4) 자릿수 및 이진 성질 + 수식
    let digitSum = 0n;
    let digitProd = 1n;
    let digitSqSum = 0n;
    const freq = new Array(10).fill(0);
    for (let i = 0; i < len; i++) {
      const d = absStr.charCodeAt(i) - 48;
      freq[d]++;
      const dBig = BigInt(d);
      digitSum += dBig;
      digitProd *= dBig;
      digitSqSum += dBig * dBig;
    }

    if (!isNeg && absStr === absStr.split("").reverse().join("")) {
      groups.digits.push({
        name: "10진 회문수",
        term: "palindrome",
        highlight: len >= 2,
        formula: len <= 22 ? `${absStr} = rev(${absStr})` : `d_1d_2…d_k = d_k…d_2d_1`
      });

      // 초회문수 (Super-palindrome: n도 회문수이고 √n도 회문수인 완전제곱수)
      if (isPos && isPerfectSquare(absN)) {
        const rtStr = isqrt(absN).toString();
        if (rtStr === rtStr.split("").reverse().join("")) {
          groups.digits.push({
            name: "초회문수",
            term: "undulating_superpal",
            highlight: len >= 3,
            formula: `${fmtBig(rtStr, 14)}^2 = ${nDisp},  ${len <= 14 ? rtStr : "√n"} = rev(${len <= 14 ? rtStr : "√n"})`
          });
        }
      }
    }

    // 파동수 (Undulating Number: 3자리 이상에서 abab... 두 숫자 교차 반복)
    if (isPos && len >= 3 && absStr[0] !== absStr[1]) {
      let isUndul = true;
      for (let i = 2; i < len; i++) {
        if (absStr[i] !== absStr[i % 2]) {
          isUndul = false;
          break;
        }
      }
      if (isUndul) {
        groups.digits.push({
          name: "파동수",
          term: "undulating_superpal",
          highlight: len >= 4,
          formula: `${len <= 16 ? absStr : absStr.slice(0, 12) + "…"}  (${absStr[0]} ↔ ${absStr[1]} 교차)`
        });
      }
    }

    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    // 셀프 넘버 (자가수, Self / Colombian Number: m + S_10(m) = n 인 생성자 m 없음)
    if (isPos) {
      const maxDigitSum = BigInt(9 * len);
      const startM = n > maxDigitSum ? n - maxDigitSum : 1n;
      let hasGen = false;
      let generatorSearchComplete = true;
      for (let m = startM; m < n; m++) {
        if (!allowWork("셀프 넘버 생성자 탐색")) { generatorSearchComplete = false; break; }
        if (m + sumDecimalDigitsStr(m.toString()) === n) {
          hasGen = true;
          break;
        }
      }
      if (!hasGen && generatorSearchComplete) {
        groups.digits.push({
          name: "셀프 넘버 (자가수)",
          term: "self_number",
          highlight: len >= 2,
          formula: `∀m ∈ ℕ : m + S_10(m) ≠ ${nDisp}`
        });
      }
    }

    // 순환수 (Cyclic Number: 2n .. len*n 이 모두 원형 회전 문자열이고 (len+1)n = 10^len - 1)
    if (isPos && len >= 2) {
      const doubled = absStr + absStr;
      let isCyclic = (n * BigInt(len + 1)) === (10n ** BigInt(len) - 1n);
      if (isCyclic) {
        for (let mult = 2n; mult <= BigInt(len); mult++) {
          if (!allowWork("순환수 검사")) { isCyclic = false; break; }
          const prodStr = (n * mult).toString().padStart(len, "0");
          if (prodStr.length !== len || !doubled.includes(prodStr)) {
            isCyclic = false;
            break;
          }
        }
      }
      if (isCyclic) {
        groups.digits.push({
          name: "순환수",
          term: "cyclic_number",
          highlight: true,
          formula: `${nDisp} × 2 = ${fmtBig(n * 2n)},  × 3 = ${fmtBig(n * 3n)},  × ${len + 1} = ${"9".repeat(Math.min(len, 12))}${len > 12 ? "…" : ""}`
        });
      }
    }

    // 리크렐 후보수 (Lychrel Candidate: 뒤집어 더하기 60회 동안 회문수 미도달)
    if (isPos && n >= 10n) {
      let curL = n;
      let reachedPal = false;
      let reverseAddComplete = true;
      let firstStepStr = "";
      for (let iter = 1; iter <= 60; iter++) {
        if (!allowWork("리크렐 후보 검사")) { reverseAddComplete = false; break; }
        const s = curL.toString();
        const rev = BigInt(s.split("").reverse().join(""));
        curL = curL + rev;
        if (iter === 1) firstStepStr = fmtBig(curL, 14);
        const cs = curL.toString();
        if (cs === cs.split("").reverse().join("")) {
          reachedPal = true;
          break;
        }
      }
      if (!reachedPal && reverseAddComplete) {
        groups.digits.push({
          name: "리크렐 후보수",
          term: "lychrel",
          highlight: true,
          formula: `${nDisp} + rev(${nDisp}) = ${firstStepStr} → … (60회 회문 미도달)`
        });
      }
    }
    if (!isNeg && binStr === binStr.split("").reverse().join("")) {
      groups.digits.push({
        name: "2진 회문수",
        term: "palindrome",
        formula: binStr.length <= 26 ? `${binStr}₂ = rev(${binStr}₂)` : `bin(n) = rev(bin(n))`
      });
    }
    if (isPos && digitSum > 0n && n % digitSum === 0n) {
      const qHarshad = n / digitSum;
      const sumPart = len <= 12 ? `s_10(${nDisp}) = ${absStr.split("").join(" + ")} = ${fmtBig(digitSum)}` : `s_10(${nDisp}) = ${fmtBig(digitSum)}`;
      groups.digits.push({
        name: "하샤드 수",
        term: "harshad",
        highlight: len >= 2,
        formula: `${sumPart},  ${nDisp} ÷ ${fmtBig(digitSum)} = ${fmtBig(qHarshad, 18)}`,
        displayExplanation: "s₁₀(n)은 n의 십진 각 자릿수의 합입니다."
      });

      // 모란 수 (Moran Number: n / digitSum 이 소수)
      if (qHarshad >= 2n && isProbablePrime(qHarshad)) {
        groups.digits.push({
          name: "모란 수",
          term: "zuckerman_moran",
          highlight: true,
          formula: `${nDisp} ÷ s_10(${nDisp}) = ${nDisp} ÷ ${fmtBig(digitSum)} = ${fmtBig(qHarshad, 18)} ∈ ℙ`,
          displayExplanation: "s₁₀(n)은 n의 십진 각 자릿수의 합입니다."
        });
      }

      // 다중 하샤드 수 (Multiple Harshad Number: n / s_10(n)도 다시 하샤드 수)
      if (qHarshad >= 2n) {
        const qStr = qHarshad.toString(10);
        let qDSum = 0n;
        for (let i = 0; i < qStr.length; i++) qDSum += BigInt(qStr.charCodeAt(i) - 48);
        if (qDSum > 0n && qHarshad % qDSum === 0n) {
          groups.digits.push({
            name: "다중 하샤드 수",
            term: "harshad",
            formula: `${nDisp} ÷ ${fmtBig(digitSum)} = ${fmtBig(qHarshad, 14)},  ${fmtBig(qHarshad, 14)} ÷ ${fmtBig(qDSum)} = ${fmtBig(qHarshad / qDSum, 14)}`,
            displayExplanation: "s₁₀(n)은 n의 십진 각 자릿수의 합입니다."
          });
        }
      }
    }

    // 모저–드 브루인 수 (4진 표기에 0, 1만 사용 = 서로 다른 4^k의 합)
    if (isPos) {
      const b4 = n.toString(4);
      if (/^[01]+$/.test(b4)) {
        const terms = [];
        for (let i = 0; i < b4.length; i++) {
          if (b4[i] === "1") terms.push(`4^${b4.length - 1 - i}`);
        }
        const expr = terms.length <= 8 ? terms.join(" + ") : `${b4.slice(0, 14)}…₄`;
        groups.digits.push({
          name: "모저–드 브루인 수",
          term: "moser_cantor",
          formula: `${nDisp} = ${expr}`
        });
      }

      // 칸토어 정수 (3진 표기에 1이 없음)
      const b3 = n.toString(3);
      if (!b3.includes("1")) {
        groups.digits.push({
          name: "칸토어 정수",
          term: "moser_cantor",
          formula: `${nDisp} = ${b3.length <= 24 ? b3 : b3.slice(0, 16) + "…"}₃  (자릿수 ∈ {0, 2})`
        });
      }

      // 8진 회문수 & 16진 회문수
      const octStr = n.toString(8);
      if (octStr.length >= 2 && octStr === octStr.split("").reverse().join("")) {
        groups.digits.push({
          name: "8진 회문수",
          term: "palindrome",
          formula: `${nDisp} = ${octStr.length <= 24 ? octStr : octStr.slice(0, 16) + "…"}₈`
        });
      }
      const hexStr = n.toString(16).toUpperCase();
      if (hexStr.length >= 2 && hexStr === hexStr.split("").reverse().join("")) {
        groups.digits.push({
          name: "16진 회문수",
          term: "palindrome",
          formula: `${nDisp} = ${hexStr.length <= 24 ? hexStr : hexStr.slice(0, 16) + "…"}₁₆`
        });
      }

      // 이중 기수 회문수 (10진 & 2진 동시 회문)
      if (len >= 2 && absStr === absStr.split("").reverse().join("") && binStr === binStr.split("").reverse().join("")) {
        groups.digits.push({
          name: "이중 기수 회문수",
          term: "palindrome",
          highlight: true,
          formula: `${nDisp}₁₀ = ${binStr.length <= 24 ? binStr : binStr.slice(0, 16) + "…"}₂`
        });
      }

      // 단조 증가수 / 단조 감소수 (2자리 이상, 모든 자릿수 동일 제외)
      if (len >= 2) {
        let nonDec = true, nonInc = true;
        for (let i = 1; i < len; i++) {
          if (absStr[i] < absStr[i - 1]) nonDec = false;
          if (absStr[i] > absStr[i - 1]) nonInc = false;
          if (!nonDec && !nonInc) break;
        }
        if (nonDec && !nonInc) {
          groups.digits.push({
            name: "단조 증가수",
            term: "monotonic_digits",
            formula: len <= 12 ? absStr.split("").join(" ≤ ") : `d_1 ≤ d_2 ≤ … ≤ d_${len}`
          });
        } else if (nonInc && !nonDec) {
          groups.digits.push({
            name: "단조 감소수",
            term: "monotonic_digits",
            formula: len <= 12 ? absStr.split("").join(" ≥ ") : `d_1 ≥ d_2 ≥ … ≥ d_${len}`
          });
        }
      }
    }

    // 주케르만 수 (Zuckerman Number: 자릿수의 곱으로 나누어떨어지는 자연수)
    if (isPos && digitProd > 0n && n % digitProd === 0n) {
      const prodLhs = len <= 10 ? absStr.split("").join(" × ") : `∏ d_i`;
      groups.digits.push({
        name: "주케르만 수",
        term: "zuckerman_moran",
        highlight: len >= 2,
        formula: `${prodLhs} = ${fmtBig(digitProd, 14)},  ${nDisp} ÷ ${fmtBig(digitProd, 14)} = ${fmtBig(n / digitProd, 16)}`
      });
    }

    // 팩토리온 (Factorion: 각 자릿수 계승의 합 = n, 최대 7자리 이하에서만 존재)
    if (isPos) {
      const DIGIT_FACTS = [1n, 1n, 2n, 6n, 24n, 120n, 720n, 5040n, 40320n, 362880n];
      let fSum = 0n;
      for (let i = 0; i < len; i++) fSum += DIGIT_FACTS[absStr.charCodeAt(i) - 48];
      if (fSum === n) {
        groups.digits.push({
          name: "팩토리온",
          term: "factorion_munchhausen",
          highlight: true,
          formula: `${absStr.split("").map(c => c + "!").join(" + ")} = ${nDisp}`
        });
      }
    }

    // 뮌하우젠 수 (Münchhausen Number: ∑ d^d = n, 0^0 = 1 정통 규약 기준 1, 3435)
    if (isPos && !absStr.includes("0")) {
      const SELF_POW = [1n, 1n, 4n, 27n, 256n, 3125n, 46656n, 823543n, 16777216n, 387420489n];
      let mSum = 0n;
      for (let i = 0; i < len; i++) mSum += SELF_POW[absStr.charCodeAt(i) - 48];
      if (mSum === n) {
        groups.digits.push({
          name: "뮌하우젠 수",
          term: "factorion_munchhausen",
          highlight: len >= 2,
          formula: `${absStr.split("").map(c => `${c}^${c}`).join(" + ")} = ${nDisp}`
        });
      }
    }

    // 디사리움 수 (Disarium Number: d_1^1 + d_2^2 + ... + d_k^k = n, 2자리 이상 강조)
    if (isPos && len >= 2) {
      let disSum = 0n;
      for (let i = 0; i < len; i++) {
        const d = BigInt(absStr.charCodeAt(i) - 48);
        disSum += d ** BigInt(i + 1);
        if (disSum > n) break;
      }
      if (disSum === n) {
        const lhs = len <= 9
          ? absStr.split("").map((c, idx) => `${c}^${idx + 1}`).join(" + ")
          : `∑ d_i^i`;
        groups.digits.push({
          name: "디사리움 수",
          term: "disarium",
          highlight: true,
          formula: `${lhs} = ${nDisp}`
        });
      }
    }

    onProgress({ isPrimeAbs, groups, relationResults });
    await yieldSlice();
    // 키스 수 (Keith / Repfigit Number: 자릿수 초기항 k-덧셈 재귀에서 자기 자신 도달)
    if (isPos && len >= 2) {
      const qTerms = absStr.split("").map(c => BigInt(c));
      let runningSum = qTerms.reduce((a, b) => a + b, 0n);
      const generated = [];
      while (runningSum < n && allowWork("키스 수 탐색")) {
        generated.push(runningSum);
        qTerms.push(runningSum);
        const dropped = qTerms.shift();
        runningSum = runningSum + runningSum - dropped;
      }
      if (runningSum === n) {
        generated.push(n);
        const trail = generated.length <= 6
          ? generated.map(x => fmtBig(x, 12)).join(" → ")
          : `${generated.slice(0, 3).map(x => fmtBig(x, 10)).join(" → ")} → … → ${nDisp}`;
        groups.digits.push({
          name: "키스 수",
          term: "keith",
          highlight: true,
          formula: `${absStr.split("").join(", ")} → ${trail}`
        });
      }
    }
    if (isPos) {
      const pows = [];
      for (let d = 0; d <= 9; d++) pows.push(BigInt(d) ** BigInt(len));
      let sumPow = 0n;
      for (let i = 0; i < len; i++) {
        sumPow += pows[absStr.charCodeAt(i) - 48];
        if (sumPow > n) break;
      }
      if (sumPow === n) {
        const lhs = len <= 9
          ? absStr.split("").map(ch => `${ch}^${len}`).join(" + ")
          : `∑ d_i^${len}`;
        groups.digits.push({
          name: "암스트롱 수 (자아도취 수)",
          term: "armstrong",
          highlight: len >= 2,
          formula: `${lhs} = ${nDisp}`
        });
      }
    }
    // 스파이 수 (Spy Number: 자릿수의 합 = 자릿수의 곱)
    if (isPos) {
      let dSum = 0n;
      let dProd = 1n;
      for (let i = 0; i < len; i++) {
        const d = BigInt(absStr.charCodeAt(i) - 48);
        dSum += d;
        dProd *= d;
      }
      if (dSum === dProd) {
        const sumExpr = len <= 10 ? absStr.split("").join(" + ") : `∑ d_i`;
        const prodExpr = len <= 10 ? absStr.split("").join(" × ") : `∏ d_i`;
        groups.digits.push({
          name: "스파이 수",
          term: "spy_number",
          highlight: len >= 2,
          formula: `${sumExpr} = ${prodExpr} = ${fmtBig(dSum, 12)}`
        });
      }
    }
    if (!isNeg && modPow(n, 2n, 10n ** BigInt(len)) === n) {
      const eq = len <= 10
        ? `${nDisp}^2 = ${fmtBig(n * n, 22)} ≡ ${nDisp} (mod 10^${len})`
        : `n^2 ≡ n (mod 10^${len})`;
      groups.digits.push({ name: "자기동형수", term: "kaprekar_automorphic", highlight: len >= 2, formula: eq });
    }
    if (isPos) {
      if (n === 1n) {
        groups.digits.push({ name: "카프리카 수", term: "kaprekar_automorphic", formula: `1^2 = 0 + 1 = 1` });
      } else {
        const sqStr = (n * n).toString(10);
        for (let i = 1; i < sqStr.length; i++) {
          if (!allowWork("카프리카 수 검사")) break;
          const left = BigInt(sqStr.slice(0, i));
          const right = BigInt(sqStr.slice(i));
          if (right > 0n && left + right === n) {
            groups.digits.push({
              name: "카프리카 수",
              term: "kaprekar_automorphic",
              highlight: true,
              formula: `${nDisp}^2 = ${fmtBig(n * n, 22)}  ⇒  ${fmtBig(left, 14)} + ${fmtBig(right, 14)} = ${nDisp}`
            });
            break;
          }
        }
      }
    }

    const distinctDigits = freq.filter(c => c > 0).length;
    if (isPos && len >= 2 && distinctDigits === 1) {
      if (absStr[0] === "1") {
        groups.digits.push({
          name: "레퓨닛 (Repunit)",
          term: "repdigit_pandigital",
          highlight: true,
          formula: `(10^${len} − 1) ÷ 9 = ${nDisp}`
        });
      }
      groups.digits.push({
        name: "단일숫자수 (Repdigit)",
        term: "repdigit_pandigital",
        formula: `${absStr[0]} × (10^${len} − 1) ÷ 9 = ${nDisp}`
      });
    }
    if (len >= 10 && distinctDigits === 10) {
      groups.digits.push({
        name: "범숫자수 (Pandigital)",
        term: "repdigit_pandigital",
        highlight: true,
        formula: `{0, 1, 2, 3, 4, 5, 6, 7, 8, 9} ⊂ digits(${nDisp})`
      });
    }

    if (isPos) {
      if (n === 1n) {
        groups.digits.push({ name: "행복한 수", term: "happy", formula: `1^2 = 1` });
      } else {
        let cur = digitSqSum;
        const chain = [nDisp, fmtBig(cur, 12)];
        const seen = new Set([cur.toString()]);
        while (cur !== 1n) {
          let next = 0n;
          const s = cur.toString();
          for (let i = 0; i < s.length; i++) {
            const d = BigInt(s.charCodeAt(i) - 48);
            next += d * d;
          }
          cur = next;
          if (chain.length < 9) chain.push(fmtBig(cur, 12));
          if (cur === 1n || seen.has(cur.toString())) break;
          seen.add(cur.toString());
        }
        if (cur === 1n) {
          if (chain[chain.length - 1] !== "1") chain.push("…", "1");
          groups.digits.push({
            name: "행복한 수",
            term: "happy",
            highlight: true,
            formula: chain.join(" → ")
          });
        }
      }
    }

    if (!isNeg) {
      let popcount = 0;
      for (let i = 0; i < binStr.length; i++) {
        if (binStr[i] === "1") popcount++;
      }
      const isEvil = popcount % 2 === 0;
      const binPart = binStr.length <= 22 ? `${nDisp} = ${binStr}₂  ⇒  ` : "";
      groups.digits.push({
        name: isEvil ? "사악한 수" : "가증스러운 수",
        term: "evil_odious",
        formula: `${binPart}s_2(${nDisp}) = ${popcount} ≡ ${isEvil ? 0 : 1} (mod 2)`,
        displayExplanation: "s₂(n)은 n을 이진법으로 나타냈을 때 1의 개수(2진 자릿수 합)입니다."
      });
    }

    return { isPrimeAbs, groups, relationResults };
  }

  // --- 2단계 완전 소인수분해 완료 후 약수·소인수 성질 + 순수 수식 생성 ---
  async function collectDeepProperties(n, sortedFactors, isPrimeAbs, onProgress = () => {}) {
    workStarts = new Map();
    const absN = absBig(n);
    const isPos = n > 0n;
    const isZero = n === 0n;
    const nDisp = fmtBig(n, 20);
    const absDisp = fmtBig(absN, 20);
    const divisorProps = [];
    const extraAlgebraic = [];
    const extraDigits = [];
    const relationResults = collectTaxonomyFactors(n, sortedFactors);
    const factorConfidence = sortedFactors.every(f => f.p < (1n << 64n)) ? "proven" : "probable";
    const illustration = isPos ? {data:divisorDisplayData(n,sortedFactors), sigma:sigmaFromFactors(sortedFactors)} : null;
    const publishProgress = onProgress;
    onProgress = properties => {
      if (isPos) explainDivisorProperties(divisorProps,n,sortedFactors,illustration);
      publishProgress(properties);
    };

    if (isZero) return { divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence };
    if (absN === 1n) {
      if (isPos) {
        divisorProps.push({ name: "부족수", term: "abundance", formula: `s(1) = 0 < 1` });
        divisorProps.push({ name: "고도합성수", term: "highly_composite", formula: `d(1) = 1` });
        divisorProps.push({ name: "초과잉수", term: "superabundant", formula: `σ(1)/1 = 1` });
        divisorProps.push({ name: "실용수", term: "practical", formula: `n = 1` });
        divisorProps.push({ name: "제곱 인자 없는 수", term: "squarefree", formula: `μ(1) = 1 ≠ 0` });
        divisorProps.push({ name: "타우 수", term: "refactorable", formula: `d(1) = 1, 1 ÷ 1 = 1` });
        divisorProps.push({ name: "산술수", term: "arithmetic", formula: `σ(1) ÷ d(1) = 1 ÷ 1 = 1 ∈ ℕ` });
        divisorProps.push({ name: "거의 완전수", term: "almost_perfect", formula: `s(1) = 0 = 1 − 1` });
      }
      if (isPos) extraAlgebraic.push({ name: "두 제곱수의 합인 수", term: "sum_of_squares", formula: `1^2 + 0^2 = 1` });
      if (isPos) explainDivisorProperties(divisorProps,n,sortedFactors,illustration);
      return { divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence };
    }

    let divCount = 1n;
    let divSum = 1n;
    let totient = absN;
    let lambdaVal = 1n;
    let omegaDistinct = sortedFactors.length;
    let omegaTotal = 0;
    let isSquareFree = true;
    let firstSquareFactor = null;
    let isPowerful = true;
    let expGcd = 0;
    let maxPrime = 1n;
    let factorDigitSum = 0n;
    let canBeSumOfTwoSquares = true;

    // Reuse the completed factorization rather than skipping large inputs.
    const computeExactSum = true;
    const canonicalShort = sortedFactors
      .map(f => (f.exp === 1 ? fmtBig(f.pStr, 14) : `${fmtBig(f.pStr, 14)}^${f.exp}`))
      .join(" × ");

    for (const { p, pStr, exp } of sortedFactors) {
      divCount *= BigInt(exp + 1);
      omegaTotal += exp;
      if (exp >= 2) {
        isSquareFree = false;
        if (!firstSquareFactor) firstSquareFactor = p;
      }
      if (exp < 2) isPowerful = false;
      expGcd = expGcd === 0 ? exp : Number(gcd(BigInt(expGcd), BigInt(exp)));
      if (p > maxPrime) maxPrime = p;
      factorDigitSum += BigInt(exp) * sumDecimalDigitsStr(pStr);
      totient = (totient / p) * (p - 1n);

      let pkLambda;
      if (p === 2n) pkLambda = exp === 1 ? 1n : exp === 2 ? 2n : 1n << BigInt(exp - 2);
      else pkLambda = (p ** BigInt(exp - 1)) * (p - 1n);
      lambdaVal = lcmBig(lambdaVal, pkLambda);

      if (p % 4n === 3n && exp % 2 === 1) canBeSumOfTwoSquares = false;
      if (computeExactSum) {
        divSum *= (p ** BigInt(exp + 1) - 1n) / (p - 1n);
      }
    }

    if (isPos && absN % divCount === 0n) {
      divisorProps.push({ name: "타우 수", term: "refactorable", formula: `d(${nDisp}) = ${fmtBig(divCount)}, ${nDisp} ÷ ${fmtBig(divCount)} = ${fmtBig(absN / divCount)}` });
    }
    if (isPos && computeExactSum && divSum % divCount === 0n) {
      divisorProps.push({ name: "산술수", term: "arithmetic", formula: `σ(${nDisp}) ÷ d(${nDisp}) = ${fmtBig(divSum)} ÷ ${fmtBig(divCount)} = ${fmtBig(divSum / divCount)} ∈ ℕ` });
    }
    if (isPos) {
      const factorDigits = sortedFactors.reduce((sum, f) => sum + f.pStr.length + (f.exp > 1 ? String(f.exp).length : 0), 0);
      if (factorDigits < absN.toString().length) divisorProps.push({ name: "절약수", term: "frugal", formula: `${nDisp} = ${canonicalShort}, 표기 숫자 ${factorDigits}개 < 원래 ${absN.toString().length}자리` });
      if (!isPrimeAbs && gcd(absN, divSum) === 1n) divisorProps.push({ name: "더피니안 수", term: "duffinian", formula: `gcd(${nDisp}, σ(${nDisp})) = gcd(${nDisp}, ${fmtBig(divSum)}) = 1` });
      if (!isPrimeAbs && sortedFactors.every(f => (absN / f.p - 1n) % f.p === 0n)) divisorProps.push({ name: "주가 수", term: "giuga", formula: `∀p | ${nDisp} : p | (${nDisp}/p − 1)` });
      const reciprocals = sortedFactors.reduce((sum, f) => sum + absN / f.p, 1n);
      if (reciprocals === absN) divisorProps.push({ name: "일차 유사완전수", term: "primary_pseudoperfect", formula: `1 + ${sortedFactors.map(f => `${nDisp}/${fmtBig(f.pStr)}`).join(" + ")} = ${nDisp}` });
      if (divSum === 2n * absN - 1n) divisorProps.push({ name: "거의 완전수", term: "almost_perfect", formula: `s(${nDisp}) = ${fmtBig(divSum - absN)} = ${nDisp} − 1` });
    }
    onProgress({ divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence });
    await yieldSlice();
    if (isPos) {
      if (isPerfectValue(divCount) === true && isPerfectValue(divSum) === true) divisorProps.push({ name: "숭고수", term: "sublime", highlight: true, formula: `d(${nDisp}) = ${fmtBig(divCount)}, σ(${nDisp}) = ${fmtBig(divSum)} (둘 다 완전수)` });
      let superperfect = false;
      if ((absN & 1n) === 0n) {
        // Suryanarayana: even superperfect numbers are powers of 2,
        // with 2n-1 prime. No second factorization is needed.
        superperfect = (absN & (absN - 1n)) === 0n && isProbablePrime(divSum);
      } else if (isPerfectSquare(absN)) {
        // Kanold: an odd superperfect number must be a square.
        const sigmaFactors = quickSyncFactorize(divSum, 150);
        superperfect = sigmaFactors.complete && sigmaFromFactors(sigmaFactors.factors) === 2n * absN;
      }
      if (superperfect) divisorProps.push({ name: "초완전수", term: "superperfect", formula: `σ(σ(${nDisp})) = σ(${fmtBig(divSum)}) = ${fmtBig(2n * absN)} = 2n` });
    }
    if (isPos && !isPrimeAbs) {
      const distinctSum = sortedFactors.reduce((sum, f) => sum + sumDecimalDigitsStr(f.pStr), 0n);
      if (sumDecimalDigitsStr(absN.toString()) === distinctSum) {
        divisorProps.push({ name: "혹스 수", term: "hoax", formula: `S_10(${nDisp}) = ${fmtBig(distinctSum)} = ${sortedFactors.map(f => `S_10(${fmtBig(f.pStr)})`).join(" + ")} (서로 다른 소인수)` });
      }
      if (isSquareFree && sortedFactors.every(f => (absN + 1n) % (f.p + 1n) === 0n)) {
        divisorProps.push({ name: "뤼카–카마이클 수", term: "lucas_carmichael", highlight: true, formula: `n + 1 = ${fmtBig(absN + 1n)}, ${sortedFactors.map(f => `${fmtBig(f.p + 1n)} | ${fmtBig(absN + 1n)}`).join(", ")} (무제곱인자 합성수)` });
      }
    }

    onProgress({ divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence });
    await yieldSlice();
    // 고도합성수 (Highly Composite Number) 및 초과잉수 (Superabundant Number)
    const { HIGHLY_COMPOSITE_MAP, SUPERABUNDANT_MAP } = isPos ? getExtremalMaps(absN, sortedFactors) : { HIGHLY_COMPOSITE_MAP: new Map(), SUPERABUNDANT_MAP: new Map() };
    if (isPos && HIGHLY_COMPOSITE_MAP.has(absN.toString())) {
      const hc = HIGHLY_COMPOSITE_MAP.get(absN.toString());
      divisorProps.push({
        name: "고도합성수",
        term: "highly_composite",
        highlight: true,
        formula: `d(${nDisp}) = ${fmtBig(hc.divs)} > max_{m < ${nDisp}} d(m) = ${fmtBig(hc.prevMax)}`
      });
    }
    if (isPos && SUPERABUNDANT_MAP.has(absN.toString())) {
      const sa = SUPERABUNDANT_MAP.get(absN.toString());
      const ratioApprox = absN <= 10n ** 15n ? (Number(sa.sigma) / Number(absN)).toFixed(3) : "최고치";
      divisorProps.push({
        name: "초과잉수",
        term: "superabundant",
        highlight: true,
        formula: `σ(${nDisp}) ÷ ${nDisp} ≈ ${ratioApprox} > max_{m < ${nDisp}} (σ(m) ÷ m)`
      });
    }

    onProgress({ divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence });
    await yieldSlice();
    // 불가촉수: 기본 캐시, 큰 입력의 증인 탐색 또는 예산 내 전수 검사
    if (isPos) {
      if (await isUntouchable(absN) === true) {
        divisorProps.push({
          name: "불가촉수",
          term: "untouchable",
          highlight: true,
          formula: `∀m ∈ ℕ : s(m) ≠ ${nDisp}`
        });
      }
    }

    // 유니타리 완전수 (Unitary Perfect Number: σ*(n) = ∏(1 + p_i^{e_i}) = 2n)
    if (isPos && computeExactSum && !isPrimeAbs) {
      let uSigma = 1n;
      for (const { p, exp } of sortedFactors) {
        uSigma *= 1n + p ** BigInt(exp);
      }
      if (uSigma === 2n * absN) {
        let uChain = `σ*(${nDisp}) − ${nDisp}`;
        if (sortedFactors.length <= 4) {
          let uDivs = [1n];
          for (const { p, exp } of sortedFactors) {
            const pk = p ** BigInt(exp);
            const next = [];
            for (const d of uDivs) next.push(d, d * pk);
            uDivs = next;
          }
          uDivs.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
          uDivs.pop();
          uChain = uDivs.map(d => fmtBig(d)).join(" + ");
        }
        divisorProps.push({
          name: "유니타리 완전수",
          term: "unitary_perfect",
          highlight: true,
          formula: `${uChain} = ${nDisp}`
        });
      }
    }

    // 작도 가능 다각형 수 (가우스–반첼 정리: n >= 3 이고 홀수 소인수들이 모두 지수 1인 서로 다른 페르마 소수)
    if (isPos && absN >= 3n) {
      let isConstructible = true;
      for (const { p, exp } of sortedFactors) {
        if (p === 2n) continue;
        if (exp > 1 || !isFermatPrime(p)) {
          isConstructible = false;
          break;
        }
      }
      if (isConstructible) {
        extraAlgebraic.push({
          name: "작도 가능 다각형 수",
          term: "constructible_polygon",
          highlight: absN >= 15n && (absN & (absN - 1n)) !== 0n,
          formula: `정${nDisp}각형 작도 가능  (${nDisp} = ${canonicalShort})`
        });
      }
    }

    // 실용수 (Practical Number — Stewart 필요충분조건: p_1 = 2 이고 모든 p_i <= 1 + σ(이전 인자들의 곱))
    let isPractical = false;
    if (isPos && sortedFactors[0].p === 2n && computeExactSum) {
      isPractical = true;
      let runningSigma = (2n ** BigInt(sortedFactors[0].exp + 1) - 1n);
      for (let i = 1; i < sortedFactors.length; i++) {
        const { p, exp } = sortedFactors[i];
        if (p > 1n + runningSigma) {
          isPractical = false;
          break;
        }
        runningSigma *= (p ** BigInt(exp + 1) - 1n) / (p - 1n);
      }
      if (isPractical) {
        divisorProps.push({
          name: "실용수",
          term: "practical",
          formula: sortedFactors.length === 1
            ? `${nDisp} = 2^${sortedFactors[0].exp}  (1..${fmtBig(absN - 1n, 12)} 부분합 가능)`
            : `p_1 = 2,  ∀i : p_i ≤ 1 + σ(∏_{j<i} p_j^{e_j})`
        });
      }
    }

    onProgress({ divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence });
    await yieldSlice();
    // 약수 목록은 자릿수·개수가 아니라 예상 작업 메모리로 제한
    let allDivisors = null;
    if (isPos && allowMemory("약수 목록", divCount * BigInt(absN.toString().length * 2 + 64))) {
      let divs = [1n];
      for (const { p, exp } of sortedFactors) {
        const next = [];
        let pp = 1n;
        for (let e = 0; e <= exp; e++) {
          for (const d of divs) next.push(d * pp);
          pp *= p;
        }
        divs = next;
      }
      divs.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
      allDivisors = divs;
    }

    if (isPos && !allDivisors) noteIncomplete("약수 목록 생성 한도로 일부 약수 기반 성질 미판정");
    if (isPos && divSum > 2n * absN && !isPractical && !allDivisors) noteIncomplete("약수 목록 메모리 예산으로 반완전수·기묘한 수 미판정");
    let properSumChain = null;
    if (allDivisors && allDivisors.length <= 12) {
      properSumChain = allDivisors.slice(0, -1).map(d => fmtBig(d)).join(" + ");
    }

    if (isPos && computeExactSum) {
      const aliquot = divSum - absN;
      const aliqDisp = fmtBig(aliquot, 18);
      const midExpr = properSumChain && properSumChain.length <= 42
        ? `${properSumChain} = ${aliqDisp}`
        : `σ(${nDisp}) − ${nDisp} = ${aliqDisp}`;

      if (aliquot === absN) {
        divisorProps.push({
          name: "완전수",
          term: "abundance",
          highlight: true,
          formula: `s(${nDisp}) = ${properSumChain || aliqDisp} = ${nDisp}`
        });
      } else if (aliquot > absN) {
        divisorProps.push({
          name: "과잉수",
          term: "abundance",
          formula: `s(${nDisp}) = ${midExpr} > ${nDisp}`
        });
        if (divSum % absN === 0n) {
          const k = divSum / absN;
          divisorProps.push({
            name: `${k}-배수완전수`,
            term: "abundance",
            highlight: true,
            formula: `σ(${nDisp}) = ${fmtBig(divSum, 18)} = ${k} × ${nDisp}`
          });
        }

        // 반완전수 vs 기묘한 수 판별 (과잉수에 대하여 진약수 부분합 탐색)
        if (!isPractical && allDivisors) {
          const proper = allDivisors.slice(0, -1);
          const result = await findDivisorSubset(proper, absN);
          const chosen = result.chosen, exhausted = result.exhausted;
          const foundSemi = chosen !== null;
          if (foundSemi && chosen) {
            chosen.reverse();
            const sumTxt = chosen.length <= 8
              ? chosen.map(x => fmtBig(x)).join(" + ")
              : `${chosen.slice(0, 5).map(x => fmtBig(x)).join(" + ")} + … (${chosen.length}개 진약수)`;
            divisorProps.push({
              name: "반완전수",
              term: "semiperfect_weird",
              formula: `${sumTxt} = ${nDisp}`
            });
          } else if (isPractical) {
            divisorProps.push({
              name: "반완전수",
              term: "semiperfect_weird",
              formula: `실용수 & s(${nDisp}) > ${nDisp}  ⇒  ∃D ⊂ 진약수 : ∑D = ${nDisp}`
            });
          } else if (exhausted && !foundSemi) {
            divisorProps.push({
              name: "기묘한 수",
              term: "semiperfect_weird",
              highlight: true,
              formula: `s(${nDisp}) = ${aliqDisp} > ${nDisp},  ∀D ⊂ 진약수 : ∑D ≠ ${nDisp}`
            });
          }
        } else if (isPractical) {
          divisorProps.push({
            name: "반완전수",
            term: "semiperfect_weird",
            formula: `실용수 & s(${nDisp}) > ${nDisp}  ⇒  ∃D ⊂ 진약수 : ∑D = ${nDisp}`
          });
        }
      } else {
        divisorProps.push({
          name: "부족수",
          term: "abundance",
          formula: `s(${nDisp}) = ${midExpr} < ${nDisp}`
        });
      }

      if (divSum % absN !== 0n && (2n * divSum) % absN === 0n) {
        const k = (2n * divSum) / absN;
        if ((k & 1n) === 1n) {
          divisorProps.push({
            name: "헤미완전수",
            term: "hemiperfect",
            highlight: true,
            formula: `σ(${nDisp}) / ${nDisp} = ${k}/2  (σ(${nDisp}) = ${fmtBig(divSum, 18)})`
          });
        }
      }

      // 3-평활수 & 7-평활수
      const maxPF = sortedFactors.length > 0 ? sortedFactors[sortedFactors.length - 1].p : 1n;
      const minPF = sortedFactors.length > 0 ? sortedFactors[0].p : 1n;
      if (maxPF <= 3n) {
        divisorProps.push({
          name: "3-평활수",
          term: "smooth_number",
          formula: `max(p | ${nDisp}) = ${maxPF} ≤ 3`
        });
      } else if (maxPF <= 7n) {
        divisorProps.push({
          name: "7-평활수",
          term: "smooth_number",
          formula: `max(p | ${nDisp}) = ${maxPF} ≤ 7`
        });
      }
      if (minPF >= 5n) {
        divisorProps.push({
          name: "5-거친 수",
          term: "rough_number",
          formula: `min(p | ${nDisp}) = ${fmtBig(minPF, 14)} ≥ 5`
        });
      }

      // 조르당–폴랴 수 (팩토리얼들의 곱)
      if (absN > 1n && minPF === 2n) {
        const facts = [];
        let fv = 1n;
        for (let k = 2; ; k++) {
          fv *= BigInt(k);
          if (fv > absN) break;
          if (absN % fv === 0n) facts.push([k, fv]);
        }
        let jpResult = null;
        const dfsJP = (rem, maxIdx, chosen) => {
          if (jpResult || !allowWork("조르당–폴랴 수 탐색")) return;
          if (rem === 1n) { jpResult = chosen.slice(); return; }
          for (let i = maxIdx; i >= 0; i--) {
            const [k, f] = facts[i];
            if (rem % f === 0n) {
              chosen.push(k);
              dfsJP(rem / f, i, chosen);
              chosen.pop();
              if (jpResult) return;
            }
          }
        };
        if (facts.length > 0) dfsJP(absN, facts.length - 1, []);
        if (jpResult) {
          const expr = jpResult.length <= 10 ? jpResult.map(k => `${k}!`).join(" × ") : `${jpResult.slice(0, 6).map(k => `${k}!`).join(" × ")} × …`;
          divisorProps.push({
            name: "조르당–폴랴 수",
            term: "jordan_polya",
            highlight: jpResult.length >= 2,
            formula: `${expr} = ${nDisp}`
          });
        }
      }

      // 3-준소수 (Ω(n) = 3)
      const totalOmega = sortedFactors.reduce((acc, x) => acc + x.exp, 0);
      if (totalOmega === 3) {
        const expanded = [];
        for (const { p, exp } of sortedFactors) {
          for (let i = 0; i < exp; i++) expanded.push(fmtBig(p, 12));
        }
        divisorProps.push({
          name: "3-준소수",
          term: "almost_prime",
          formula: `${nDisp} = ${expanded.join(" × ")}  (Ω = 3)`
        });
      }

      // 풀레 수 (밑 2 페르마 유사소수) & 강유사소수 (밑 2)
      if (!isPrimeAbs && absN > 1n && (absN & 1n) === 1n && modPow(2n, absN - 1n, absN) === 1n) {
        divisorProps.push({
          name: "풀레 수",
          term: "pseudoprime_base2",
          highlight: true,
          formula: `2^(${nDisp} − 1) ≡ 1 (mod ${nDisp}),  ${nDisp} ∉ ℙ`
        });
        let d = absN - 1n, sPow = 0;
        while ((d & 1n) === 0n) { d >>= 1n; sPow++; }
        let x = modPow(2n, d, absN);
        let isStrong2 = x === 1n || x === absN - 1n;
        for (let r = 1; !isStrong2 && r < sPow; r++) {
          x = (x * x) % absN;
          if (x === absN - 1n) isStrong2 = true;
        }
        if (isStrong2) {
          divisorProps.push({
            name: "강유사소수 (밑 2)",
            term: "pseudoprime_base2",
            highlight: true,
            formula: `2^d ≡ ±1 또는 2^(2^r·d) ≡ −1 (mod ${nDisp}),  ${nDisp} ∉ ℙ`
          });
        }
      }

      // 큰 수에 대한 두 양의 세제곱수의 합 약수 기반 고속 판정: n = (a+b)(a^2 - ab + b^2)
      if (allDivisors && absN > 1000000000000n) {
        const cubePairs = [];
        for (const d of allDivisors) {
          const q = absN / d;
          if (4n * q < d * d) continue;
          const rem = 4n * q - d * d;
          if (rem % 3n !== 0n) continue;
          const diffSq = rem / 3n;
          if (!isPerfectSquare(diffSq)) continue;
          const diff = isqrt(diffSq);
          if (diff >= d || ((d - diff) & 1n) !== 0n) continue;
          const a = (d - diff) / 2n;
          const b = (d + diff) / 2n;
          if (a > 0n && a <= b) cubePairs.push([a, b]);
        }
        if (cubePairs.length > 0) {
          const eq = cubePairs.slice(0, 3).map(([a, b]) => `${fmtBig(a, 12)}^3 + ${fmtBig(b, 12)}^3`).join(" = ") + ` = ${nDisp}`;
          if (cubePairs.length >= 2) {
            divisorProps.push({
              name: "택시형 다중 세제곱 합 수",
              term: "sum_of_cubes",
              highlight: true,
              formula: eq
            });
          } else {
            divisorProps.push({
              name: "두 양의 세제곱수의 합인 수",
              term: "sum_of_cubes",
              formula: eq
            });
          }
        }
      }

      let isAmicable = false;
      if (aliquot > 1n && aliquot !== absN) {
        const mf = quickSyncFactorize(aliquot, 200);
        if (mf.complete) {
          let s2 = 1n;
          for (const { p, exp } of mf.factors) s2 *= (p ** BigInt(exp + 1) - 1n) / (p - 1n);
          if (s2 - aliquot === absN) {
            isAmicable = true;
            divisorProps.push({
              name: "우애수 (친화수)",
              term: "amicable",
              highlight: true,
              formula: `s(${nDisp}) = ${aliqDisp},  s(${aliqDisp}) = ${nDisp}`
            });
          }
        }
      }

      // 사교수 (Sociable Number: 주기 k >= 3 인 진약수 합 순환 고리)
      if (!isAmicable && aliquot > 1n && aliquot !== absN) {
        let cur = aliquot;
        const cycle = [nDisp, fmtBig(cur, 14)];
        const visited = new Set([absN.toString(), cur.toString()]);
        let period = 0;
        for (let step = 2; allowWork("사교수 순환 탐색", 2000); step++) {
          if (cur <= 1n) break;
          const cf = quickSyncFactorize(cur, 60);
          if (!cf.complete) break;
          let sig = 1n;
          for (const { p, exp } of cf.factors) sig *= (p ** BigInt(exp + 1) - 1n) / (p - 1n);
          const next = sig - cur;
          if (next === absN) {
            period = step;
            cycle.push(nDisp);
            break;
          }
          if (visited.has(next.toString())) break;
          visited.add(next.toString());
          if (cycle.length < 7) cycle.push(fmtBig(next, 12));
          cur = next;
        }
        if (period >= 3) {
          const cycStr = period <= 6
            ? cycle.join(" → ")
            : `${cycle.slice(0, 4).join(" → ")} → … (${period}주기) → ${nDisp}`;
          divisorProps.push({
            name: `사교수 (${period}주기)`,
            term: "sociable",
            highlight: true,
            formula: cycStr
          });
        }
      }
      if (aliquot > 2n) {
        const candB = aliquot - 1n;
        if (candB !== absN && candB > 1n) {
          const bf = quickSyncFactorize(candB, 200);
          if (bf.complete) {
            let sb = 1n;
            for (const { p, exp } of bf.factors) sb *= (p ** BigInt(exp + 1) - 1n) / (p - 1n);
            if ((sb - candB) - 1n === absN) {
              const cbDisp = fmtBig(candB, 18);
              divisorProps.push({
                name: "부부수 (혼약수)",
                term: "amicable",
                highlight: true,
                formula: `s(${nDisp}) − 1 = ${cbDisp},  s(${cbDisp}) − 1 = ${nDisp}`
              });
            }
          }
        }
      }

      if ((absN * divCount) % divSum === 0n) {
        const hVal = (absN * divCount) / divSum;
        divisorProps.push({
          name: "오레 조화수",
          term: "harmonic_number",
          highlight: true,
          formula: `H(${nDisp}) = (${nDisp} × ${fmtBig(divCount, 12)}) ÷ ${fmtBig(divSum, 16)} = ${fmtBig(hVal, 14)} ∈ ℕ`
        });
      }
    }

    if (isSquareFree) {
      const sfExpr = sortedFactors.length <= 6
        ? `${absDisp} = ${sortedFactors.map(f => `${fmtBig(f.pStr, 12)}^1`).join(" × ")}  (∀e_i = 1)`
        : `∀p | ${absDisp} : p^2 ∤ ${absDisp}  (∀e_i = 1)`;
      divisorProps.push({ name: "제곱 인자 없는 수", term: "squarefree", formula: sfExpr });
    } else {
      const sqP = fmtBig(firstSquareFactor, 12);
      const sqP2 = fmtBig(firstSquareFactor * firstSquareFactor, 16);
      divisorProps.push({
        name: "제곱 인자 있는 수",
        term: "squarefree",
        formula: `${sqP}^2 = ${sqP2} | ${absDisp}  (μ = 0)`
      });
    }

    if (isPos && omegaTotal === 2) {
      const pairExpr = sortedFactors.length === 1
        ? `${fmtBig(sortedFactors[0].pStr)} × ${fmtBig(sortedFactors[0].pStr)}`
        : `${fmtBig(sortedFactors[0].pStr)} × ${fmtBig(sortedFactors[1].pStr)}`;
      divisorProps.push({
        name: "반소수",
        term: "semiprime_sphenic",
        highlight: true,
        formula: `${nDisp} = ${pairExpr}  (Ω = 2)`
      });

      // 블룸 정수 (Blum Integer: 서로 다른 두 4k+3 꼴 소수의 곱)
      if (
        sortedFactors.length === 2 &&
        sortedFactors[0].p % 4n === 3n &&
        sortedFactors[1].p % 4n === 3n
      ) {
        divisorProps.push({
          name: "블룸 정수",
          term: "blum_integer",
          highlight: true,
          formula: `${nDisp} = ${pairExpr}  (${fmtBig(sortedFactors[0].pStr)}, ${fmtBig(sortedFactors[1].pStr)} ≡ 3 mod 4)`
        });
      }
    } else if (isPos && omegaTotal === 3 && omegaDistinct === 3) {
      divisorProps.push({
        name: "쐐기수",
        term: "semiprime_sphenic",
        highlight: true,
        formula: `${nDisp} = ${sortedFactors.map(f => fmtBig(f.pStr, 12)).join(" × ")}  (ω = Ω = 3)`
      });
    }

    if (isPos && !isPrimeAbs && isSquareFree && omegaDistinct >= 3 && (absN & 1n) === 1n) {
      const nm1 = absN - 1n;
      let isCarm = true;
      for (const { p } of sortedFactors) {
        if (nm1 % (p - 1n) !== 0n) { isCarm = false; break; }
      }
      if (isCarm) {
        const nm1Disp = fmtBig(nm1, 16);
        const divChecks = sortedFactors
          .slice(0, 4)
          .map(f => `${fmtBig(f.p - 1n, 10)} | ${nm1Disp}`)
          .join(",  ") + (sortedFactors.length > 4 ? ", …" : "");
        divisorProps.push({
          name: "카마이클 수",
          term: "carmichael",
          highlight: true,
          formula: `n − 1 = ${nm1Disp}  ⇒  ${divChecks}`
        });
      }
    }

    if (isPos && isPowerful) {
      divisorProps.push({
        name: "강력한 수",
        term: "powerful_achilles",
        highlight: true,
        formula: `${nDisp} = ${canonicalShort}  (∀e_i ≥ 2)`
      });
      if (expGcd === 1) {
        const expList = sortedFactors.slice(0, 5).map(f => f.exp).join(", ");
        divisorProps.push({
          name: "아킬레스 수",
          term: "powerful_achilles",
          highlight: true,
          formula: `∀e_i ≥ 2,  gcd(${expList}) = 1`
        });
      }
    }

    if (isPos) {
      if (maxPrime <= 5n) {
        divisorProps.push({
          name: "정규수 (5-평활수)",
          term: "smooth_regular",
          highlight: true,
          formula: `${nDisp} = ${canonicalShort}  (∀p_i ∈ {2, 3, 5})`
        });
      } else if (maxPrime <= 7n) {
        divisorProps.push({
          name: "7-평활수",
          term: "smooth_regular",
          formula: `${nDisp} = ${canonicalShort}  (∀p_i ≤ 7)`
        });
      }
    }

    if (isPos && !isPrimeAbs) {
      const selfSum = sumDecimalDigitsStr(absN.toString());
      if (selfSum === factorDigitSum) {
        const lhs = absN.toString().length <= 10
          ? absN.toString().split("").join("+")
          : `S_10(${nDisp})`;
        const rhsParts = [];
        if (omegaTotal <= 8) {
          for (const { pStr, exp } of sortedFactors) {
            const pTerm = pStr.length === 1 ? pStr : `(${pStr.split("").join("+")})`;
            for (let i = 0; i < exp; i++) rhsParts.push(pTerm);
          }
        }
        const rhs = rhsParts.length > 0 ? rhsParts.join(" + ") : `∑ e_i s_10(p_i)`;
        const smithLhs = len <= 12 ? `s_10(${nDisp}) = ${absStr.split("").join(" + ")}` : `s_10(${nDisp})`;
        divisorProps.push({
          name: "스미스 수",
          term: "smith",
          highlight: true,
          formula: `${smithLhs} = ${fmtBig(selfSum)} = ${rhs}`,
          displayExplanation: "s₁₀(n)은 n의 십진 각 자릿수의 합입니다."
        });
      }
    }

    if (isPos && lambdaVal === totient) {
      divisorProps.push({
        name: "법 원시근을 갖는 수",
        term: "primitive_root_modulus",
        formula: `λ(${nDisp}) = φ(${nDisp}) = ${fmtBig(totient, 18)}`
      });
    }

    onProgress({ divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence });
    await yieldSlice();
    // 비토션트 짝수 (Even Nontotient: 짝수이면서 φ(m) = n 인 해 m 이 전혀 존재하지 않는 수)
    if (isPos && (absN & 1n) === 0n && allDivisors) {
      if (hasTotientSolution(absN, allDivisors) === false) {
        divisorProps.push({
          name: "비토션트 짝수",
          term: "nontotient",
          highlight: true,
          formula: `∀m ∈ ℕ : φ(m) ≠ ${nDisp}`
        });
      }
    }

    // 완전 토션트 수 (Perfect Totient Number: ∑ φ^k(n) = n, 홀수에서 존재)
    if (isPos && (absN & 1n) === 1n) {
      let curPhi = totient;
      let phiSum = curPhi;
      const phiTerms = [fmtBig(curPhi, 12)];
      let ok = true;
      while (curPhi > 1n && allowWork("완전 토션트 수 탐색", 2000)) {
        if (phiSum > absN) { ok = false; break; }
        const tf = quickSyncFactorize(curPhi, 60);
        if (!tf.complete) { ok = false; break; }
        let nextPhi = curPhi;
        for (const { p } of tf.factors) nextPhi = (nextPhi / p) * (p - 1n);
        curPhi = nextPhi;
        phiSum += curPhi;
        if (phiTerms.length < 8) phiTerms.push(fmtBig(curPhi, 12));
      }
      if (ok && curPhi === 1n && phiSum === absN) {
        if (phiTerms[phiTerms.length - 1] !== "1") phiTerms.push("…", "1");
        divisorProps.push({
          name: "완전 토션트 수",
          term: "perfect_totient",
          highlight: true,
          formula: `${phiTerms.join(" + ")} = ${nDisp}`
        });
      }
    }

    onProgress({ divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence });
    await yieldSlice();
    // 뱀파이어 수 (Vampire Number: 짝수 자리 합성수의 약수 송곳니 탐색)
    const decLen = absN.toString().length;
    if (isPos && !isPrimeAbs && decLen >= 4 && decLen % 2 === 0 && allDivisors) {
      const half = decLen / 2;
      const lowFang = 10n ** BigInt(half - 1);
      const highFang = 10n ** BigInt(half) - 1n;
      const targetSorted = absN.toString().split("").sort().join("");
      const fangPairs = [];
      for (const x of allDivisors) {
        if (x < lowFang) continue;
        const y = absN / x;
        if (x > y) break;
        if (y > highFang) continue;
        if (x % 10n === 0n && y % 10n === 0n) continue;
        if ((x.toString() + y.toString()).split("").sort().join("") === targetSorted) {
          fangPairs.push(`${fmtBig(x)} × ${fmtBig(y)}`);
        }
      }
      if (fangPairs.length > 0) {
        extraDigits.push({
          name: "뱀파이어 수",
          term: "vampire",
          highlight: true,
          formula: `${fangPairs.slice(0, 3).join(" = ")} = ${nDisp}`
        });
      }
    }

    // 사다리꼴수 / 예분수 (Polite Number: 2의 거듭제곱이 아닌 모든 3 이상 자연수의 최소 길이 연속 자연수 합)
    if (isPos && absN >= 3n && (absN & (absN - 1n)) !== 0n) {
      const exp2 = sortedFactors[0].p === 2n ? sortedFactors[0].exp : 0;
      const oddFactorObj = sortedFactors[0].p === 2n ? sortedFactors[1] : sortedFactors[0];
      if (oddFactorObj) {
        const twoPowNext = 1n << BigInt(exp2 + 1);
        const pOdd = oddFactorObj.p;
        const lenConsec = twoPowNext < pOdd ? twoPowNext : pOdd;
        const startA = (lenConsec & 1n) === 1n
          ? (absN / lenConsec) - (lenConsec - 1n) / 2n
          : (absN - (lenConsec * (lenConsec - 1n)) / 2n) / lenConsec;
        const sumExpr = lenConsec <= 5n
          ? Array.from({ length: Number(lenConsec) }, (_, i) => fmtBig(startA + BigInt(i), 14)).join(" + ")
          : `${fmtBig(startA, 12)} + ${fmtBig(startA + 1n, 12)} + … + ${fmtBig(startA + lenConsec - 1n, 12)}`;
        extraAlgebraic.push({
          name: "사다리꼴수 (예분수)",
          term: "polite_trapezoidal",
          formula: `${sumExpr} = ${nDisp}`
        });
      }
    }

    if (isPos && canBeSumOfTwoSquares) {
      const sqFormula = relationResults.two_squares.displayFormula;
      if (isPos) extraAlgebraic.push({ name: "두 제곱수의 합인 수", term: "sum_of_squares", formula: sqFormula });
    }

    if (isPos) explainDivisorProperties(divisorProps,n,sortedFactors,illustration);
    return { divisorProps, extraAlgebraic, extraDigits, relationResults, factorConfidence };
  }

  workerScope.onmessage = async function (e) {
    const { jobId, rawInput } = e.data;
    currentJobId = jobId;
    incompleteReasons = new Set();
    const t0 = performance.now();

    try {
      const n = BigInt(rawInput);
      const absN = absBig(n);
      const isNeg = n < 0n;

      const fundamental = [
        { name: n > 0n ? "양의 정수 (자연수)" : n < 0n ? "음의 정수" : "영 (Zero)", term: "sign", formula: n > 0n ? "n > 0" : n < 0n ? "n < 0" : "n = 0" },
        { name: (absN & 1n) === 0n ? "짝수" : "홀수", term: "parity", formula: (absN & 1n) === 0n ? "n ≡ 0 (mod 2)" : "n ≡ 1 (mod 2)" }
      ];
      const publishFast = (result, stage = "fast") => {
        if (jobId !== currentJobId) return;
        workerScope.postMessage({ jobId, stage, data: { nStr: n.toString(), absStr: absN.toString(), koreanReading: formatKoreanReading(n), isPrimeAbs: result.isPrimeAbs, groups: result.groups, relationResults: result.relationResults || {} } });
      };
      publishFast({ groups: { fundamental, primeTraits: [], algebraic: [], digits: [] } }, "basic");
      await yieldSlice();
      const fastRes = await collectFastProperties(n, publishFast);
      collectCoverageNotes(n);
      if (jobId !== currentJobId) return;

      workerScope.postMessage({
        jobId,
        stage: "fast",
        elapsedMs: Math.round(performance.now() - t0),
        data: {
          nStr: n.toString(),
          absStr: absN.toString(),
          koreanReading: formatKoreanReading(n),
          isPrimeAbs: fastRes.isPrimeAbs,
          groups: fastRes.groups,
          relationResults: fastRes.relationResults
        }
      });

      let sortedFactors = [];
      if (absN >= 2n) {
        if (fastRes.isPrimeAbs) {
          sortedFactors = [{ p: absN, pStr: absN.toString(), exp: 1 }];
        } else {
          const res = await factorizeContinuous(absN, isNeg, jobId, liveStep => {
            if (jobId === currentJobId) {
              workerScope.postMessage({
                jobId,
                stage: "factor_live",
                data: liveStep
              });
            }
          });
          if (res === null || jobId !== currentJobId) return;
          sortedFactors = res;
        }
      }

      if (jobId !== currentJobId) return;

      if (absN >= 2n) remember(factorMemo, absN.toString(), sortedFactors, 64);
      const deepProps = await collectDeepProperties(n, sortedFactors, fastRes.isPrimeAbs, properties => {
        if (jobId === currentJobId) workerScope.postMessage({ jobId, stage: "properties", data: properties });
      });
      if (jobId !== currentJobId) return;
      const derivationSteps = buildFullDerivationSteps(absN, isNeg, sortedFactors, fastRes.isPrimeAbs);

      let canonicalFactorization = "";
      if (absN >= 2n) {
        const signPrefix = isNeg ? "−1 × " : "";
        canonicalFactorization = signPrefix + sortedFactors
          .map(f => (f.exp === 1 ? fmtBig(f.pStr, 20) : `${fmtBig(f.pStr, 20)}^${f.exp}`))
          .join(" × ");
      }

      workerScope.postMessage({
        jobId,
        stage: "deep",
        elapsedMs: Math.round(performance.now() - t0),
        data: {
          canonicalFactorization,
          isPrimeAbs: fastRes.isPrimeAbs,
          derivationSteps,
          divisorProps: deepProps.divisorProps,
          extraAlgebraic: deepProps.extraAlgebraic,
          extraDigits: deepProps.extraDigits,
          relationResults: deepProps.relationResults,
          factorConfidence: deepProps.factorConfidence,
          incompleteReasons: [...incompleteReasons]
        }
      });
    } catch (err) {
      if (jobId === currentJobId) {
        workerScope.postMessage({
          jobId,
          stage: "error",
          error: err.message || "정수 해석 중 오류가 발생했습니다."
        });
      }
    }
  };
}

if (typeof WorkerGlobalScope !== "undefined" && self instanceof WorkerGlobalScope) {
  __compendiumWorkerMain(self);
} else if (typeof window !== "undefined") {
  window.__COMPENDIUM_WORKER_MAIN = __compendiumWorkerMain;
}
