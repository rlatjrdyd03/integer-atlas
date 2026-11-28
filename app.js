// 프론트엔드 컨트롤러: 순수 성질 전용 렌더링 + 끊김 없는 연속 소인수분해 시연
(function () {
  "use strict";

  const SPECIMENS_NATURAL = [
    { expr: "28", label: "28 (완전수·키스 수)" },
    { expr: "60", label: "60 (유니타리 완전수·고도합성수)" },
    { expr: "70", label: "70 (기묘한 수)" },
    { expr: "196", label: "196 (리크렐 후보수)" },
    { expr: "220", label: "220 (우애수)" },
    { expr: "1260", label: "1260 (뱀파이어 수)" },
    { expr: "1729", label: "1729 (택시수·카마이클 수)" },
    { expr: "3435", label: "3435 (뮌하우젠 수)" },
    { expr: "3797", label: "3797 (양방향 절단 소수)" },
    { expr: "142857", label: "142857 (순환수)" },
    { expr: "2^64 + 1", label: "2⁶⁴+1 (20자리 합성수)" }
  ];

  const SPECIMENS_INTEGER = [
    { expr: "0", label: "0 (영·짝수)" },
    { expr: "-1", label: "−1 (단수·홀수)" },
    { expr: "-43", label: "−43 (음의 소원)" },
    { expr: "-1728", label: "−1728 (완전세제곱수)" },
    { expr: "28", label: "28 (완전수)" },
    { expr: "1729", label: "1729 (택시수·카마이클 수)" },
    { expr: "2^67 - 1", label: "2⁶⁷−1 (메르센 합성수 분해)" }
  ];

  const RANDOM_POOL_NATURAL = [
    "6", "12", "19", "28", "30", "45", "72", "73", "120", "140", "153", "220", "284",
    "376", "496", "561", "1729", "8128", "65537", "2^31 - 1", "2^32 + 1", "25!"
  ];
  const RANDOM_POOL_INTEGER = [
    "0", "-1", "-2", "-7", "-28", "-64", "-125", "-343", "-1001", "220", "496", "1729", "2^64 + 1"
  ];

  let currentMode = "natural";
  let jobCounter = 0;
  let activeJobId = 0;
  let lastDispatchedPayload = null;
  let fallbackActive = false;
  let fallbackReady = false;
  let fallbackQueue = [];
  let debounceTimer = null;
  let worker = null;
  let workerGeneration = 0;
  let analysisRunning = false;
  let analysisOutcome = "idle";
  let analysisReasons = [];
  const resultCache = new Map();
  let lastFastResult = null;

  let activeGlossaryKey = "sum_of_cubes";
  let activeClickedPropName = null;
  let glossaryIndexExpanded = false;
  let factorAnimTimer = null;
  let factorLadderHidden = false;
  let currentGroupsState = null;
  let currentRelationResults = {};
  let latestProjection = null;
  let mobileGlossarySelection = null;
  let relationConflicts = [];
  let ancestorOwnerId = null;
  let currentNStr = "1729";

  // DOM 참조
  const elInput = document.getElementById("numberInput");
  const elModeNatural = document.getElementById("modeNaturalBtn");
  const elModeInteger = document.getElementById("modeIntegerBtn");
  const elStepPrevBtn = document.getElementById("stepPrevBtn");
  const elStepNextBtn = document.getElementById("stepNextBtn");
  const elValidation = document.getElementById("validationMsg");
  const elSpecimenList = document.getElementById("specimenList");
  const elEmptyStateBox = document.getElementById("emptyStateBox");
  const elActiveEntryContent = document.getElementById("activeEntryContent");

  const elDisplayNumber = document.getElementById("displayNumber");
  const elDisplayReading = document.getElementById("displayReading");
  const elTableProperties = document.getElementById("tableProperties");
  const elSecFactorization = document.getElementById("secFactorization");
  const elFactorizationPanel = document.getElementById("factorizationPanel");
  const elDeepLoading = document.getElementById("deepLoadingIndicator");

  const elToggleGlossaryBtn = document.getElementById("toggleGlossaryIndexBtn");
  const elGlossaryToggleLabel = document.getElementById("glossaryToggleLabel");
  const elGlossaryIndexList = document.getElementById("glossaryIndexList");
  const elMobileDrawer = document.getElementById("mobileFootnoteDrawer");
  const elCloseFootnoteBtn = document.getElementById("closeFootnoteBtn");
  const elMarginaliaBox = document.getElementById("marginaliaBox");
  const elAnalysisStatus = document.getElementById("analysisStatus");
  const elStopAnalysis = document.getElementById("stopAnalysisBtn");
  const elAnalysisDetails = document.getElementById("analysisDetails");
  const elAnalysisReasons = document.getElementById("analysisReasons");
  const elAncestorDialog = document.getElementById("ancestorDialog");
  const elAncestorDialogTitle = document.getElementById("ancestorDialogTitle");
  const elAncestorDialogBody = document.getElementById("ancestorDialogBody");

  function updateAnalysisStatus(outcome = analysisOutcome, reasons = analysisReasons) {
    analysisOutcome = outcome;
    analysisReasons = reasons;
    const count = latestProjection ? latestProjection.confirmedCount : currentGroupsState ? Object.values(currentGroupsState).reduce((sum, items) => sum + items.length, 0) : 0;
    const labels = { running: "성질 분석 중…", complete: "지원 범위 분석 완료", partial: "분석 종료 · 일부 미판정", stopped: "분석 중단 · 일부 미판정", error: "분석 종료 · 일부 미판정", idle: "입력을 기다리는 중" };
    if (relationConflicts.length && outcome === "complete") outcome = "partial";
    reasons = [...new Set([...reasons, ...relationConflicts])];
    elAnalysisStatus.textContent = `${labels[outcome]}${outcome === "idle" ? "" : ` · 현재 ${count}개 발견`}`;
    elStopAnalysis.hidden = !analysisRunning;
    elAnalysisDetails.hidden = reasons.length === 0;
    elAnalysisReasons.replaceChildren(...reasons.map(reason => {
      const item = document.createElement("li");
      item.textContent = reason;
      return item;
    }));
  }

  function cancelAnalysis(showStatus = false) {
    if (debounceTimer) clearTimeout(debounceTimer);
    activeJobId = ++jobCounter;
    lastDispatchedPayload = null;
    workerGeneration++;
    if (worker && typeof worker.terminate === "function") worker.terminate();
    worker = null;
    fallbackActive = false;
    fallbackReady = false;
    fallbackQueue = [];
    analysisRunning = false;
    elDeepLoading.hidden = true;
    stopFactorAnimation();
    if (showStatus) {
      stopFactorAnimation();
      updateAnalysisStatus("stopped", ["사용자가 계산을 중단했습니다. 확인된 결과는 유지하며, 나머지 성질은 미판정입니다."]);
    }
  }

  // --- Web Worker 초기화 (http/file 모두 백그라운드 Web Worker 우선 구동) ---
  function initWorker() {
    if (window.location.protocol === "file:") {
      createInlineWorkerFallback();
      return;
    }
    try {
      worker = new Worker("worker.js?v=taxonomy-1");
      const createdWorker = worker;
      worker.onmessage = handleWorkerMessage;
      worker.onerror = function (e) {
        if (worker !== createdWorker) return;
        if (e && typeof e.preventDefault === "function") e.preventDefault();
        createdWorker.terminate();
        createInlineWorkerFallback();
      };
    } catch (_err) {
      createInlineWorkerFallback();
    }
  }

  function createInlineWorkerFallback() {
    if (fallbackActive) return;
    fallbackActive = true;
    fallbackReady = false;
    const generation = workerGeneration;

    worker = {
      postMessage: function (msg) {
        fallbackQueue = [msg];
      }
    };

    if (lastDispatchedPayload && lastDispatchedPayload.jobId === activeJobId) {
      fallbackQueue = [lastDispatchedPayload];
    }

    const script = document.createElement("script");
    script.src = "worker.js?v=taxonomy-1";
    script.onload = function () {
      if (generation !== workerGeneration) return;
      const workerFn = window.__COMPENDIUM_WORKER_MAIN;
      if (typeof workerFn === "function") {
        try {
          const blob = new Blob([`(${workerFn.toString()})(self);`], { type: "application/javascript" });
          const blobUrl = URL.createObjectURL(blob);
          const realWorker = new Worker(blobUrl);
          URL.revokeObjectURL(blobUrl);
          realWorker.onmessage = handleWorkerMessage;
          realWorker.onerror = () => {
            if (generation === workerGeneration) handleWorkerMessage({ data: { jobId: activeJobId, stage: "error", error: "백그라운드 Worker를 시작하지 못했습니다. 정적 웹 서버에서 다시 열어 주세요." } });
          };
          worker = realWorker;
          fallbackReady = true;
        } catch (_blobErr) {
          worker = {
            postMessage: function (msg) {
              handleWorkerMessage({ data: { jobId: msg.jobId, stage: "error", error: "백그라운드 계산을 사용할 수 없습니다. 정적 웹 서버에서 다시 열어 주세요." } });
            }
          };
          fallbackReady = true;
        }

        if (fallbackQueue.length > 0) {
          const pending = fallbackQueue.pop();
          fallbackQueue = [];
          worker.postMessage(pending);
        }
      }
    };
    script.onerror = () => {
      if (generation === workerGeneration) handleWorkerMessage({ data: { jobId: activeJobId, stage: "error", error: "계산 엔진을 불러오지 못했습니다." } });
    };
    document.head.appendChild(script);
  }

  // --- 입력 파서 ---
  function parseIntegerInput(raw) {
    const trimmed = raw.trim().replace(/,/g, "").replace(/_/g, "").replace(/−/g, "-");
    if (!trimmed) return { ok: false, empty: true };

    if (/^[+-]?\d+$/.test(trimmed)) {
      if (trimmed.length > 5000) {
        return { ok: false, message: "최대 5,000자리 이하의 정수를 입력해 주십시오." };
      }
      return { ok: true, value: BigInt(trimmed) };
    }

    const factMatch = trimmed.match(/^([+-]?)(\d+)!$/);
    if (factMatch) {
      const sign = factMatch[1] === "-" ? -1n : 1n;
      const k = parseInt(factMatch[2], 10);
      if (k > 800) return { ok: false, message: "계승(k!) 표기는 800! 이하까지만 지원합니다." };
      let res = 1n;
      for (let i = 2n; i <= BigInt(k); i++) res *= i;
      return { ok: true, value: sign * res };
    }

    const powMatch = trimmed.match(/^([+-]?\d+)\s*\^\s*(\d+)(?:\s*([+-])\s*(\d+))?$/);
    if (powMatch) {
      const base = BigInt(powMatch[1]);
      const exp = parseInt(powMatch[2], 10);
      if (exp > 4096 || (base !== 0n && base !== 1n && base !== -1n && exp * powMatch[1].replace(/[+-]/, "").length > 4500)) {
        return { ok: false, message: "거듭제곱 결과가 허용 자릿수(약 4,500자리)를 초과합니다." };
      }
      let val = base ** BigInt(exp);
      if (powMatch[3] && powMatch[4]) {
        const offset = BigInt(powMatch[4]);
        val = powMatch[3] === "+" ? val + offset : val - offset;
      }
      return { ok: true, value: val };
    }

    return {
      ok: false,
      message: "유효한 정수 형식이 아닙니다. 10진 정수(예: 1729, −43) 또는 거듭제곱·계승식(예: 2^64+1, 40!)을 입력하십시오."
    };
  }

  function formatThousands(numStr) {
    const isNeg = numStr.startsWith("-");
    const digits = isNeg ? numStr.slice(1) : numStr;
    if (digits.length > 90) {
      return `${isNeg ? "−" : ""}${digits.slice(0, 36)} … ${digits.slice(-24)} (총 ${digits.length}자리)`;
    }
    return (isNeg ? "−" : "") + digits.replace(/\B(?=(\d{3})+(?!\d))/g, ",");
  }

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function typographicMath(str) {
    return String(str)
      .replace(/(^|[\s(×=,|:])-(?=\d|[a-zA-Z]|p\b)/g, "$1−")
      .replace(/\s-\s/g, " − ");
  }

  function formatMathHtml(str) {
    return escapeHtml(typographicMath(str))
      .replace(/\^\(([^)]+)\)/g, "<sup>$1</sup>")
      .replace(/\^([−-]?\d+|[a-zA-Z]+)/g, "<sup>$1</sup>")
      .replace(/_\{([^}]+)\}/g, "<sub>$1</sub>")
      .replace(/_(\d+|[a-zA-Z]+)/g, "<sub>$1</sub>");
  }

  function stopFactorAnimation() {
    if (factorAnimTimer) {
      clearTimeout(factorAnimTimer);
      factorAnimTimer = null;
    }
  }

  // --- 모드 전환 ---
  function setDomainMode(mode) {
    currentMode = mode;
    const isNat = mode === "natural";
    elModeNatural.classList.toggle("active", isNat);
    elModeNatural.setAttribute("aria-pressed", String(isNat));
    elModeInteger.classList.toggle("active", !isNat);
    elModeInteger.setAttribute("aria-pressed", String(!isNat));

    renderSpecimens();
    triggerAnalysis(true);
  }

  function renderSpecimens() {
    const list = currentMode === "natural" ? SPECIMENS_NATURAL : SPECIMENS_INTEGER;
    elSpecimenList.innerHTML = list
      .map(item => `<button type="button" class="specimen-item" data-expr="${escapeHtml(item.expr)}">${escapeHtml(item.label)}</button>`)
      .join("");
  }

  function showValidation(msg, offerSwitchToZ) {
    elValidation.hidden = false;
    elValidation.innerHTML = escapeHtml(msg) +
      (offerSwitchToZ ? ` <button type="button" id="switchModeInlineBtn">모든 정수(ℤ) 모드로 전환</button>` : "");
    if (offerSwitchToZ) {
      const btn = document.getElementById("switchModeInlineBtn");
      if (btn) btn.addEventListener("click", () => setDomainMode("integer"));
    }
  }

  function hideValidation() {
    elValidation.hidden = true;
    elValidation.innerHTML = "";
  }

  function syncStepperState(parsedVal) {
    if (!elStepPrevBtn) return;
    if (parsedVal !== null && currentMode === "natural" && parsedVal <= 1n) {
      elStepPrevBtn.disabled = true;
    } else {
      elStepPrevBtn.disabled = false;
    }
  }

  function stepIntegerBy(delta) {
    const parsed = parseIntegerInput(elInput.value);
    let nextVal;
    if (!parsed.ok) {
      nextVal = currentMode === "natural" ? 1n : 0n;
    } else {
      nextVal = parsed.value + delta;
      if (currentMode === "natural" && nextVal < 1n) nextVal = 1n;
    }
    elInput.value = nextVal.toString();
    triggerAnalysis(true);
  }

  function triggerAnalysis(immediate = false) {
    closeMobileGlossary();
    if (elAncestorDialog.open) elAncestorDialog.close();
    const wasRunning = analysisRunning;
    cancelAnalysis(false);
    if (wasRunning) updateAnalysisStatus("stopped", ["입력이 변경되어 이전 계산을 중단했습니다."]);
    const run = () => {
      const parsed = parseIntegerInput(elInput.value);
      if (!parsed.ok) {
        if (parsed.empty) {
          // 빈 입력칸일 때는 붉은 에러 배너를 띄우지 않고 차분한 대기 화면 표시
          hideValidation();
          stopFactorAnimation();
          activeJobId = ++jobCounter;
          syncStepperState(null);
          elActiveEntryContent.hidden = true;
          elEmptyStateBox.hidden = false;
          updateAnalysisStatus("idle", []);
        } else {
          showValidation(parsed.message, false);
          updateAnalysisStatus("stopped", ["입력 오류로 계산하지 않았습니다."]);
        }
        return;
      }

      const n = parsed.value;
      syncStepperState(n);
      if (currentMode === "natural" && n <= 0n) {
        showValidation(
          `현재 '양의 정수(ℕ) 모드'에서는 1 이상의 자연수만 다룹니다. ${n === 0n ? "0" : "음의 정수"}의 성질을 보려면 '모든 정수(ℤ) 모드'로 전환하십시오.`,
          true
        );
        updateAnalysisStatus("stopped", ["정의역에 맞는 정수를 입력해 주세요."]);
        return;
      }

      hideValidation();
      elEmptyStateBox.hidden = true;
      elActiveEntryContent.hidden = false;
      stopFactorAnimation();
      activeJobId = ++jobCounter;
      activeClickedPropName = null;
      currentNStr = n.toString();
      lastFastResult = null;
      currentRelationResults = {};
      latestProjection = null;
      relationConflicts = [];
      currentGroupsState = { fundamental: [], primeTraits: [], divisorProps: [], algebraic: [], digits: [] };
      elDisplayNumber.textContent = formatThousands(currentNStr);
      elDisplayReading.hidden = true;
      elSecFactorization.hidden = true;
      elFactorizationPanel.replaceChildren();
      elAnalysisDetails.open = false;
      analysisRunning = true;
      updateAnalysisStatus("running", []);
      renderPropertyTable(currentGroupsState, false);

      const payload = { jobId: activeJobId, rawInput: n.toString() };
      lastDispatchedPayload = payload;
      const cached = resultCache.get(payload.rawInput);
      if (cached) {
        handleWorkerMessage({ data: { jobId: activeJobId, stage: "fast", data: cached.fast } });
        handleWorkerMessage({ data: { jobId: activeJobId, stage: "deep", data: cached.deep } });
        return;
      }
      initWorker();
      worker.postMessage(payload);
    };

    if (immediate) run();
    else debounceTimer = setTimeout(run, 160);
  }

  // --- 성질 목록 렌더링 (각 성질 이름 옆에 도출 근거 수식을 항상 함께 표시) ---
  elTableProperties.addEventListener("click", event => {
    const trigger = event.target.closest("[data-ancestor-owner]");
    if (!trigger) return;
    const property = latestProjection?.representatives.find(p => p.propertyId === trigger.dataset.ancestorOwner);
    if (!property) return;
    closeMobileGlossary();
    ancestorOwnerId = property.propertyId;
    elAncestorDialogTitle.textContent = `${property.name}의 상위 성질`;
    elAncestorDialogBody.innerHTML = property.ancestors.map(p => renderPropertyRow(p, true)).join("");
    document.documentElement.classList.add("ancestor-dialog-open");
    elAncestorDialog.showModal();
  });
  document.getElementById("closeAncestorDialogBtn").addEventListener("click", () => elAncestorDialog.close());
  elAncestorDialog.addEventListener("close", () => {
    document.documentElement.classList.remove("ancestor-dialog-open");
    const trigger = [...elTableProperties.querySelectorAll("[data-ancestor-owner]")].find(button => button.dataset.ancestorOwner === ancestorOwnerId);
    if (trigger) trigger.focus({ preventScroll: true });
    ancestorOwnerId = null;
    elAncestorDialogBody.replaceChildren();
  });
  elAncestorDialog.addEventListener("click", event => {
    if (event.target.closest("[data-term]")) {
      // Let the existing glossary click handler show the selected definition.
      elAncestorDialog.close();
      return;
    }
    const box = elAncestorDialog.getBoundingClientRect();
    if (event.target === elAncestorDialog && (event.clientX < box.left || event.clientX > box.right || event.clientY < box.top || event.clientY > box.bottom)) elAncestorDialog.close();
  });

  function renderPropertyTable(groupsState) {
    const view = window.IntegerRelations.project(groupsState, currentRelationResults, currentNStr);
    latestProjection = view;
    relationConflicts = view.conflicts;
    const items = view.representatives;
    const categories = new Map();
    for (const p of items) {
      const category = p.category === "fundamental" || p.confidence === "proven" ? p.category : "probable";
      if (!categories.has(category)) categories.set(category, []);
      categories.get(category).push(p);
    }
    elTableProperties.innerHTML = [...categories].map(([category, props]) => `<div class="ledger-row"><dt class="ledger-term">${escapeHtml(category === "probable" ? "잠정 성질" : view.categoryLabels[category] || "기타 성질")}</dt><dd class="ledger-val">${props.map(p => renderPropertyRow(p)).join("")}</dd></div>`).join("");
    syncGlossaryButtons();
    updateAnalysisStatus();
  }

  function renderPropertyRow(p, nested = false) {
      const cls = "prop-entry-btn" + (p.highlight ? " is-notable" : "") + (activeClickedPropName === p.name ? " active-term" : "");
      const proof = (nested || p.category === "fundamental" ? [] : p.proofs || []).filter(e => e.displayRelation === "special_case").map(e => `${e.conditional ? "조건을 만족해 함께 성립" : "포함 관계"}: ${e.note}`).join(" · ");
      const shortestPath = nested ? (p.inclusionPaths || []).reduce((best, path) => !best || path.length < best.length ? path : best, null) : null;
      const paths = shortestPath ? `<span class="property-inclusion-path">${shortestPath.map(step => escapeHtml(step.name)).join(' → ')}</span>` : "";
      return `<div class="prop-formula-item${nested ? " ancestor-item" : ""}" data-property-id="${escapeHtml(p.propertyId)}">
        ${paths}
        <button type="button" class="${cls}" data-term="${escapeHtml(p.term || p.propertyId)}" data-prop-name="${escapeHtml(p.name)}">${escapeHtml(p.name)}</button>
        ${p.confidence !== "proven" ? '<span class="property-probable">잠정 · 소수성 미증명</span>' : ""}
        ${p.formula ? `<span class="prop-formula-eq">${formatMathHtml(p.formula)}</span>` : ""}
        ${proof ? `<span class="property-proof">${escapeHtml(proof)}</span>` : ""}
        ${!nested && p.ancestors.length ? `<button type="button" class="text-action-btn ancestor-open-btn" data-ancestor-owner="${escapeHtml(p.propertyId)}" aria-haspopup="dialog" aria-controls="ancestorDialog">${escapeHtml(p.name)}의 상위 성질 · ${p.ancestors.length}개</button>` : ""}
      </div>`;
  }

  // --- Worker 메시지 처리 ---
  function handleWorkerMessage(e) {
    const { jobId, stage, elapsedMs, data, error } = e.data;
    if (jobId !== activeJobId) return;
    if (stage === "basic") { currentRelationResults = {}; relationConflicts = []; }
    if (data && data.relationResults) Object.assign(currentRelationResults, data.relationResults);

    if (stage === "error") {
      analysisRunning = false;
      updateAnalysisStatus("error", [error || "계산 중 오류가 발생했습니다."]);
      showValidation(error, false);
      elDeepLoading.hidden = true;
      return;
    }

    if (stage === "fast" || stage === "basic") {
      if (stage === "fast") lastFastResult = data;
      currentNStr = data.nStr;
      elDisplayNumber.textContent = formatThousands(data.nStr);

      // 만(10,000) 미만 정수(0 제외)에서는 위 숫자와 똑같이 중복되지 않도록 수사 읽기 숨김
      const showReading = data.absStr === "0" || data.absStr.length >= 5;
      if (showReading) {
        elDisplayReading.innerHTML = formatMathHtml(data.koreanReading);
        elDisplayReading.hidden = false;
      } else {
        elDisplayReading.hidden = true;
      }

      const isAbsGe2 = data.absStr !== "0" && data.absStr !== "1";
      currentGroupsState = {
        fundamental: data.groups.fundamental.map(p => ({ ...p, confidence: (p.id === "prime" || p.id === "neg_prime") && BigInt(data.absStr) >= (1n << 64n) ? "probable" : "proven" })),
        primeTraits: data.groups.primeTraits.map(p => ({ ...p, confidence: BigInt(data.absStr) >= (1n << 64n) && data.isPrimeAbs ? "probable" : "proven" })),
        divisorProps: [],
        algebraic: data.groups.algebraic.slice(),
        digits: data.groups.digits.slice()
      };

      renderPropertyTable(currentGroupsState, !data.isPrimeAbs && isAbsGe2);

      // § 2 소인수분해 영역 초기 상태 (|n| >= 2 일 때만 표시)
      if (!isAbsGe2) {
        elSecFactorization.hidden = true;
        elDeepLoading.hidden = true;
      } else {
        elSecFactorization.hidden = false;
        if (data.isPrimeAbs) {
          elDeepLoading.hidden = true;
        } else {
          elDeepLoading.hidden = true;
          const absDisp = formatThousands(data.absStr);
          const signPrefix = data.nStr.startsWith("-") ? "−1 × " : "";
          elFactorizationPanel.innerHTML = `
            <div class="factor-theater">
              <div class="factor-live-line">
                <div class="factor-live-expr">${signPrefix}<span class="factor-rem-composite">[ ${escapeHtml(absDisp)} ]</span></div>
                <span class="muted-note">소인수 탐색 시작…</span>
              </div>
            </div>
          `;
        }
      }
    } else if (stage === "factor_live") {
      // 거대 합성수 연속 분해 중 실시간 중계
      renderLiveFactorStream(data);
    } else if (stage === "deep" || stage === "properties") {
      elDeepLoading.hidden = true;

      if (currentGroupsState) {
        // 합성수의 소인수분해가 완료되면 기본 분류의 '합성수' 수식도 실제 인수분해 등식으로 교체!
        if (!data.isPrimeAbs && data.canonicalFactorization) {
          const nDisp = formatThousands(currentNStr);
          for (const item of currentGroupsState.fundamental) {
            if (item.id === "composite" || item.id === "neg_composite") {
              item.formula = `${nDisp} = ${data.canonicalFactorization}`;
            }
          }
        }
        currentGroupsState.divisorProps = (data.divisorProps || []).map(p => ({ ...p, confidence: data.factorConfidence || "proven" }));
        if (data.extraAlgebraic && data.extraAlgebraic.length > 0) {
          for (const extra of data.extraAlgebraic) {
            if (!currentGroupsState.algebraic.some(x => x.name === extra.name)) {
              currentGroupsState.algebraic.unshift({ ...extra, confidence: data.factorConfidence || "proven" });
            }
          }
        }
        if (data.extraDigits && data.extraDigits.length > 0) {
          for (const extraD of data.extraDigits) {
            if (!currentGroupsState.digits.some(x => x.name === extraD.name)) {
              currentGroupsState.digits.unshift({ ...extraD, confidence: data.factorConfidence || "proven" });
            }
          }
        }
        renderPropertyTable(currentGroupsState, false);
      }

      const absStr = currentNStr.startsWith("-") ? currentNStr.slice(1) : currentNStr;
      if (stage === "deep" && absStr !== "0" && absStr !== "1") {
        startFactorUnfolding({
          nStr: currentNStr,
          canonicalFactorization: data.canonicalFactorization,
          isPrimeAbs: data.isPrimeAbs,
          derivationSteps: data.derivationSteps
        }, false);
      }
      if (stage === "deep") {
        analysisRunning = false;
        updateAnalysisStatus(data.incompleteReasons && data.incompleteReasons.length ? "partial" : "complete", data.incompleteReasons || []);
        // Cache only finished analyses without unresolved checks; keep memory bounded.
        if (lastFastResult && !(data.incompleteReasons || []).length) {
          const entry = { fast: lastFastResult, deep: data };
          if (JSON.stringify(entry).length < 60000) {
            resultCache.delete(currentNStr);
            resultCache.set(currentNStr, entry);
            if (resultCache.size > 8) resultCache.delete(resultCache.keys().next().value);
          }
        }
      }
    }
  }

  function renderLiveFactorStream(live) {
    const foundPart = live.extractedExpr
      ? `<span class="factor-prime-confirmed">${formatMathHtml(live.extractedExpr)}</span>` + (live.remainingStr ? " × " : "")
      : "";
    const remPart = live.remainingStr
      ? `<span class="factor-rem-composite">[ 미분해 몫: ${escapeHtml(live.remainingStr)} ]</span>`
      : "";

    elFactorizationPanel.innerHTML = `
      <div class="factor-theater">
        <div class="factor-live-line">
          <div class="factor-live-expr">${foundPart}${remPart}</div>
          <span class="muted-note">${escapeHtml(live.statusNote)}</span>
        </div>
      </div>
    `;
  }

  // --- 모든 성질이 먼저 뜬 상태에서 끝까지 단계별로 분해되는 소인수분해 시연 ---
  function startFactorUnfolding(ctx, instant = false) {
    stopFactorAnimation();
    const { nStr, canonicalFactorization, isPrimeAbs, derivationSteps } = ctx;
    const finalHtml = `<span class="factor-prime-confirmed">${formatMathHtml(canonicalFactorization)}</span>`;

    // 소수인 경우 더 쪼개지지 않음을 단정히 표시
    if (isPrimeAbs || !derivationSteps || derivationSteps.length === 0) {
      elFactorizationPanel.innerHTML = `
        <div class="factor-theater">
          <div class="factor-live-line">
            <div class="factor-live-expr">${finalHtml}</div>
            <span class="muted-note">소수(기약원)이므로 더 작은 양의 정수의 곱으로 분해되지 않습니다.</span>
          </div>
        </div>
      `;
      return;
    }

    const absDisp = formatThousands(nStr.startsWith("-") ? nStr.slice(1) : nStr);
    const signPrefix = nStr.startsWith("-") ? "−1 × " : "";

    elFactorizationPanel.innerHTML = `
      <div class="factor-theater">
        <div class="factor-live-line">
          <div class="factor-live-expr" id="factorLiveExpr">
            ${signPrefix}<span class="factor-rem-composite">[ ${escapeHtml(absDisp)} ]</span>
          </div>
          <div class="factor-controls">
            <button type="button" class="factor-ctrl-btn" id="factorSkipOrReplayBtn">${instant ? "분해 과정 다시 보기" : "즉시 완료"}</button>
            <span class="sep-dot">·</span>
            <button type="button" class="factor-ctrl-btn" id="factorToggleLadderBtn">${factorLadderHidden ? "유도 과정 펼치기" : "유도 과정 접기"}</button>
          </div>
        </div>
        <div class="factor-ladder" id="factorLadderBox"${factorLadderHidden ? " hidden" : ""}>
          <div class="factor-ladder-head">
            <span>단계별 소인수 추출 유도 (총 ${derivationSteps.length}단계 완주)</span>
            <span id="factorStepStatusText">${instant ? "분해 완주" : "순차 분해 중…"}</span>
          </div>
          <ol class="factor-step-list" id="factorStepList"></ol>
        </div>
      </div>
    `;

    const elLiveExpr = document.getElementById("factorLiveExpr");
    const elStepList = document.getElementById("factorStepList");
    const elStatusTxt = document.getElementById("factorStepStatusText");
    const elSkipReplayBtn = document.getElementById("factorSkipOrReplayBtn");
    const elToggleBtn = document.getElementById("factorToggleLadderBtn");
    const elLadderBox = document.getElementById("factorLadderBox");

    let idx = 0;
    let finished = false;

    function appendStepRow(step) {
      const li = document.createElement("li");
      li.className = "factor-step-item" + (step.isFinal ? " is-final-step" : "");
      const badgeLabel = step.divisor === "∈ ℙ" || step.divisor.startsWith("×")
        ? step.divisor
        : `÷ ${formatMathHtml(step.divisor)}`;
      li.innerHTML = `
        <span class="factor-step-badge">${badgeLabel}</span>
        <span class="factor-step-detail">${formatMathHtml(step.action)}</span>
      `;
      elStepList.appendChild(li);

      if (step.remainingExpr) {
        elLiveExpr.innerHTML =
          `<span class="factor-prime-confirmed">${formatMathHtml(step.extractedExpr)}</span> × ` +
          `<span class="factor-rem-composite">[ ${escapeHtml(step.remainingExpr)} ]</span>`;
      } else {
        elLiveExpr.innerHTML = finalHtml;
      }
    }

    function finishAll() {
      stopFactorAnimation();
      while (idx < derivationSteps.length) {
        appendStepRow(derivationSteps[idx]);
        idx++;
      }
      finished = true;
      elLiveExpr.innerHTML = finalHtml;
      if (elStatusTxt) elStatusTxt.textContent = "분해 완주";
      if (elSkipReplayBtn) elSkipReplayBtn.textContent = "분해 과정 다시 보기";
    }

    elSkipReplayBtn.addEventListener("click", () => {
      if (!finished) {
        finishAll();
      } else {
        factorLadderHidden = false;
        startFactorUnfolding(ctx, false);
      }
    });

    elToggleBtn.addEventListener("click", () => {
      factorLadderHidden = !factorLadderHidden;
      elLadderBox.hidden = factorLadderHidden;
      elToggleBtn.textContent = factorLadderHidden ? "유도 과정 펼치기" : "유도 과정 접기";
    });

    if (instant) {
      finishAll();
      return;
    }

    // 단계가 많을수록 간격을 자연스럽게 빠르게 조절하되 중간에 끊지 않고 끝까지 완주
    const stepIntervalMs = derivationSteps.length <= 5 ? 340 : derivationSteps.length <= 12 ? 230 : 140;

    function runNextStep() {
      if (!document.body.contains(elStepList)) {
        stopFactorAnimation();
        return;
      }
      if (idx < derivationSteps.length) {
        appendStepRow(derivationSteps[idx]);
        idx++;
        if (elStatusTxt) {
          elStatusTxt.textContent = idx < derivationSteps.length
            ? `${idx} / ${derivationSteps.length} 단계 진행 중…`
            : "분해 완주";
        }
        if (idx < derivationSteps.length) {
          factorAnimTimer = setTimeout(runNextStep, stepIntervalMs);
        } else {
          finished = true;
          elLiveExpr.innerHTML = finalHtml;
          if (elSkipReplayBtn) elSkipReplayBtn.textContent = "분해 과정 다시 보기";
        }
      }
    }

    factorAnimTimer = setTimeout(runNextStep, 160);
  }

  // --- 우측 용어 주석란 (Marginalia) ---
  function buildGlossaryIndex() {
    const keys = Object.keys(window.MATH_GLOSSARY || {});
    elGlossaryIndexList.innerHTML = keys
      .map(k => {
        const entry = window.I18n.glossary(k);
        const shortName = entry.title.split("(")[0].trim();
        return `<button type="button" class="index-chip${k === activeGlossaryKey ? " active" : ""}" data-term="${escapeHtml(k)}">${escapeHtml(shortName)}</button>`;
      })
      .join("");
    if (elGlossaryToggleLabel) {
      elGlossaryToggleLabel.textContent = glossaryIndexExpanded ? "접기 ▴" : `펼치기 (${keys.length}) ▾`;
    }
  }

  function syncGlossaryButtons() {
    const mobile = window.matchMedia("(max-width: 940px)").matches;
    document.querySelectorAll(".prop-entry-btn").forEach(btn => {
      btn.classList.toggle("active-term", Boolean(activeClickedPropName) && btn.getAttribute("data-prop-name") === activeClickedPropName);
      if (mobile) {
        btn.setAttribute("aria-controls", "mobileFootnoteDrawer");
        btn.setAttribute("aria-expanded", String(!elMobileDrawer.hidden && mobileGlossarySelection?.key === btn.getAttribute("data-term") && mobileGlossarySelection?.name === btn.getAttribute("data-prop-name")));
      } else {
        btn.removeAttribute("aria-controls");
        btn.removeAttribute("aria-expanded");
      }
    });
  }

  function closeMobileGlossary(restoreFocus = false) {
    if (!elMobileDrawer || elMobileDrawer.hidden) return;
    const previous = mobileGlossarySelection;
    elMobileDrawer.hidden = true;
    mobileGlossarySelection = null;
    activeClickedPropName = null;
    syncGlossaryButtons();
    if (restoreFocus && previous) {
      const button = [...document.querySelectorAll(".prop-entry-btn")].find(btn => btn.getAttribute("data-term") === previous.key && btn.getAttribute("data-prop-name") === previous.name);
      if (button) button.focus({ preventScroll: true });
    }
  }

  function showGlossaryTerm(key, triggeredByUserClick = false, clickedPropName = null) {
    const entry = window.I18n.glossary(key);
    if (!entry) return;
    const mobile = window.matchMedia("(max-width: 940px)").matches;
    if (triggeredByUserClick === true && mobile && !elMobileDrawer.hidden && mobileGlossarySelection?.key === key && mobileGlossarySelection?.name === clickedPropName) {
      closeMobileGlossary();
      return;
    }
    activeGlossaryKey = key;
    if (clickedPropName !== undefined) {
      activeClickedPropName = clickedPropName;
    }

    document.getElementById("glossaryTitle").textContent = entry.title;
    document.getElementById("glossarySymbol").textContent = entry.symbol;
    document.getElementById("glossaryDef").textContent = entry.def;
    document.getElementById("glossaryNote").textContent = entry.note;
    document.getElementById("mobileGlossaryTitle").textContent = entry.title;
    document.getElementById("mobileGlossarySymbol").textContent = entry.symbol;
    document.getElementById("mobileGlossaryDef").textContent = entry.def;
    document.getElementById("mobileGlossaryNote").textContent = entry.note;

    // 우측 색인 칩은 key 기준으로, 본문 성질 버튼은 클릭된 개별 성질 이름 기준으로 정확히 하나만 강조
    document.querySelectorAll(".index-chip").forEach(chip => {
      chip.classList.toggle("active", chip.getAttribute("data-term") === key);
    });

    if (elMarginaliaBox && triggeredByUserClick !== "init") {
      elMarginaliaBox.scrollTo({ top: 0, behavior: "smooth" });
    }

    if (triggeredByUserClick === true) {
      if (elMarginaliaBox) {
        elMarginaliaBox.classList.remove("flash-highlight");
        void elMarginaliaBox.offsetWidth;
        elMarginaliaBox.classList.add("flash-highlight");
        setTimeout(() => elMarginaliaBox.classList.remove("flash-highlight"), 700);
      }

      if (mobile && elMobileDrawer) {
        elMobileDrawer.hidden = false;
        mobileGlossarySelection = { key, name: clickedPropName };
        const selected = [...document.querySelectorAll(".prop-entry-btn")].find(btn => btn.getAttribute("data-term") === key && btn.getAttribute("data-prop-name") === clickedPropName);
        if (selected) {
          const overlap = selected.getBoundingClientRect().bottom - elMobileDrawer.getBoundingClientRect().top + 12;
          if (overlap > 0) window.scrollBy({ top: overlap, behavior: "smooth" });
        }
      }
    }
    syncGlossaryButtons();
  }

  // --- 이벤트 바인딩 ---
  elStopAnalysis.addEventListener("click", () => cancelAnalysis(true));
  elModeNatural.addEventListener("click", () => setDomainMode("natural"));
  elModeInteger.addEventListener("click", () => setDomainMode("integer"));

  elInput.addEventListener("input", () => triggerAnalysis(false));
  elInput.addEventListener("keydown", e => {
    if (e.key === "Enter") {
      e.preventDefault();
      triggerAnalysis(true);
    } else if (e.key === "ArrowUp") {
      e.preventDefault();
      stepIntegerBy(1n);
    } else if (e.key === "ArrowDown") {
      e.preventDefault();
      stepIntegerBy(-1n);
    }
  });

  if (elStepPrevBtn) elStepPrevBtn.addEventListener("click", () => stepIntegerBy(-1n));
  if (elStepNextBtn) elStepNextBtn.addEventListener("click", () => stepIntegerBy(1n));

  if (elToggleGlossaryBtn) {
    elToggleGlossaryBtn.addEventListener("click", () => {
      glossaryIndexExpanded = !glossaryIndexExpanded;
      elGlossaryIndexList.hidden = !glossaryIndexExpanded;
      elToggleGlossaryBtn.setAttribute("aria-expanded", String(glossaryIndexExpanded));
      const totalKeys = Object.keys(window.MATH_GLOSSARY || {}).length;
      if (elGlossaryToggleLabel) {
        elGlossaryToggleLabel.textContent = glossaryIndexExpanded ? "접기 ▴" : `펼치기 (${totalKeys}) ▾`;
      }
    });
  }

  document.getElementById("clearBtn").addEventListener("click", () => {
    elInput.value = "";
    elInput.focus();
    triggerAnalysis(true);
  });

  document.getElementById("randomBtn").addEventListener("click", () => {
    const pool = currentMode === "natural" ? RANDOM_POOL_NATURAL : RANDOM_POOL_INTEGER;
    if (Math.random() < 0.6) {
      elInput.value = pool[Math.floor(Math.random() * pool.length)];
    } else {
      const randVal = Math.floor(Math.random() * 99999) + 2;
      elInput.value = currentMode === "integer" && Math.random() < 0.4 ? String(-randVal) : String(randVal);
    }
    triggerAnalysis(true);
  });

  elSpecimenList.addEventListener("click", e => {
    const btn = e.target.closest(".specimen-item");
    if (!btn) return;
    elInput.value = btn.getAttribute("data-expr");
    triggerAnalysis(true);
  });

  if (elCloseFootnoteBtn && elMobileDrawer) {
    elCloseFootnoteBtn.addEventListener("click", () => closeMobileGlossary(true));
  }
  document.addEventListener("keydown", event => {
    if (event.key === "Escape" && !elMobileDrawer.hidden) {
      event.preventDefault();
      closeMobileGlossary(true);
    }
  });
  window.matchMedia("(max-width: 940px)").addEventListener("change", () => {
    closeMobileGlossary();
    syncGlossaryButtons();
  });

  document.body.addEventListener("click", e => {
    const termTrigger = e.target.closest("[data-term]");
    if (termTrigger) {
      const fromIndex = Boolean(termTrigger.closest(".marginalia-index"));
      const propName = termTrigger.getAttribute("data-prop-name") || null;
      showGlossaryTerm(termTrigger.getAttribute("data-term"), !fromIndex, propName);
    }
  });

  document.addEventListener("integeratlas:languagechange", () => {
    buildGlossaryIndex();
    showGlossaryTerm(activeGlossaryKey, "init", activeClickedPropName);
  });

  // 초기 실행
  buildGlossaryIndex();
  showGlossaryTerm("sum_of_cubes", "init");
  renderSpecimens();
  triggerAnalysis(true);
})();
