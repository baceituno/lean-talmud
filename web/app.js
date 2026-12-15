(() => {
  'use strict';

  const KERNEL_COLORS = {
    Status: '#1c4b82',
    Liability: '#b55228',
    Deontic: '#2f6b43',
    MetaRules: '#6e3a6b',
    Authority: '#9c6f18',
    Mitzvot: '#3d5a80',
    Shabbat: '#1d6f8a',
    Kashrut: '#3b7a57',
    BerachotAndTefillah: '#5c4b8a',
    Moed: '#c26d1f',
    FamilyStatus: '#8f3d56',
    CivilLaw: '#7d5a2b',
    TempleAndPurity: '#4a6b5d',
    EthicsAndNoahide: '#596b34',
    OtherHalakha: '#8a8275',
    Aggadah: '#a4454f',
  };

  const KERNEL_DESCRIPTIONS = {
    Mitzvot: '613 Commandments, Tanakh Anchors, Exemption Rules',
    Shabbat: '39 Melachot, Carrying, Cooking, Electricity/Timers, Medicine, Kiddush/Havdalah, Borer, Knots, Eruv',
    Kashrut: 'Water, Species, Meat-Milk, Utensil Bliah, Kashering, Tevilah, Eggs, Insects, Fish-Meat, Ovens, Marit Ayin',
    BerachotAndTefillah: 'Blessings, Bedi\'avad, Zimun, Aliyot, Amidah Omissions, Netilat Yadayim, HaGomel, Mezuzah, Tefillin',
    Moed: 'Pesach Seder/Chametz, Yom Kippur, Sukkah, Arba Minim, Shofar, Chanukah Lamps, Megillah/Purim, Eruv Tavshilin, Nine Days',
    FamilyStatus: 'Kiddushin, Kohen Marriages, Ketubah, Gittin, Yibbum, Niddah/Ketamim, Mikveh, Yichud, Pru u\'Rvu, Cherem',
    CivilLaw: '4 Guardians, Kinyanim, Chazakah, Ribbit, Yerushah, Bal Talin, Bar Metzra, Court Oaths, Arka\'ot, Sanhedrin',
    TempleAndPurity: 'Tumah Lattice, Korbanot, Terumah, Orlah, Challah, Shemittah, Bikkurim, Nazir, Me\'ilah, Hatarat Nedarim',
    EthicsAndNoahide: '7 Noahide, Pikuach Nefesh, Lashon Hara, Kibbud Av, Tzedakah, Avelut, Kohen Tumah, Brit Milah, Pidyon HaBen, Shatnez',
    Liability: 'Four Avot Nezikin (Keren, Shen, Regel, Bor, Esh)',
    Deontic: 'Prohibition Stacking (Issur Chal Al Issur, Kolel, Mosif)',
    Authority: 'Beit Din Jurisdiction, Gezeirah Entrenchment, Hora\'at Sha\'ah',
    Status: 'Tenai, Bereirah, Hatarat Nedarim, Retroactive Nullification',
    MetaRules: 'Kal VaChomer, Dayo, Rov, Hazakah, Sfek Sfeika',
  };

  const SEDER_ORDER = ['All', 'Zeraim', 'Moed', 'Nashim', 'Nezikin', 'Kodashim', 'Tahorot'];
  const SCOPE_OPTIONS = [
    { key: 'all', label: 'All 63 Shas' },
    { key: 'bavli', label: 'Bavli Gemara (37)' },
    { key: 'mishnah', label: 'Mishnah-only (26)' },
  ];
  const PAGE_SIZE = 24;

  const LOCAL_HOSTS = new Set(['localhost', '127.0.0.1', '[::1]']);

  function isStaticHosting() {
    const raw = window.__API_BASE__ || '__PORT_8000__';
    return raw.startsWith('__PORT_') && !LOCAL_HOSTS.has(window.location.hostname);
  }

  function getApiBase() {
    const raw = window.__API_BASE__ || '__PORT_8000__';
    const unresolved = raw.startsWith('__PORT_');
    if (unresolved && !LOCAL_HOSTS.has(window.location.hostname)) {
      return null;
    }
    return unresolved ? 'http://127.0.0.1:8000' : raw;
  }

  function runStaticCorpusLookup(statement) {
    const tokens = statement
      .toLowerCase()
      .replace(/[^a-z0-9\u0590-\u05ff\s]/g, ' ')
      .split(/\s+/)
      .filter((w) => w.length >= 3 && !new Set(['the', 'and', 'for', 'with', 'that', 'this', 'from', 'can', 'you', 'does', 'are', 'not', 'when', 'what', 'how', 'under']).has(w));
    const theorems = (window.TALMUD_DATA && window.TALMUD_DATA.theorems) || [];
    const scored = theorems
      .map((t) => {
        const hay = `${t.tr} ${t.daf} ${t.ref} ${t.k} ${t.r} ${t.n} ${t.s} ${t.q}`.toLowerCase();
        let score = 0;
        for (const tok of tokens) {
          if (hay.includes(tok)) score += 1;
        }
        return { t, score };
      })
      .filter((x) => x.score > 0)
      .sort((a, b) => b.score - a.score || b.t.av - a.t.av)
      .slice(0, 6)
      .map(({ t }) => ({
        ref: t.ref,
        tractate: t.tr,
        daf: t.daf,
        kernel: t.k,
        role: t.r,
        votes: t.av,
        theorem_name: t.n,
        lean_statement: t.s,
        lean_proof: t.p,
        quote: t.q,
      }));
    return {
      verdict: 'OUT_OF_KERNEL',
      kernel: scored.length ? scored[0].kernel : null,
      lean_elapsed_ms: 0,
      explanation:
        'Static hosting mode: showing the closest pre-compiled Lean 4.36.0 corpus theorems matching your query. To run live Lean 4.36.0 compilation and on-demand proofs, point window.__API_BASE__ to a running lean-talmud api_server.py backend or open the live Perplexity preview.',
      related_theorems: scored,
      source_passages: [],
    };
  }

  const CHECKER_EXAMPLES = [
    {
      label: 'Dairy in ben-yomo meat pot? (Refuted)',
      mode: 'natural',
      text: 'If you accidentally cook dairy soup in a clean metal meat pot used within the last 24 hours, is the soup kosher?',
    },
    {
      label: 'Kasher earthenware? (Refuted)',
      mode: 'natural',
      text: 'Can an earthenware pot that absorbed hot non-kosher food be kashered by hagalah?',
    },
    {
      label: 'Reheat cold soup on Shabbat? (Refuted)',
      mode: 'natural',
      text: 'Can you reheat cold fully cooked chicken soup in a kli rishon on Shabbat according to the Rema?',
    },
    {
      label: 'Is water kosher? (Proved)',
      mode: 'natural',
      text: 'Is plain water kosher and pareve?',
    },
    {
      label: 'Interest without heter iska? (Refuted)',
      mode: 'natural',
      text: 'Is charging stipulated interest on a loan between two Jews permitted without a heter iska?',
    },
    {
      label: 'Wool + linen shatnez? (Proved)',
      mode: 'natural',
      text: 'Is a garment made of sheep wool and linen flax prohibited as shatnez?',
    },
    {
      label: 'Electric Chanukah bulb? (Refuted)',
      mode: 'natural',
      text: 'Can you fulfill the mitzvah of lighting Chanukah candles using an electric light bulb instead of oil or wax?',
    },
    {
      label: 'Kohen at brother-in-law funeral? (Refuted)',
      mode: 'natural',
      text: 'Can a Kohen become ritually impure to attend the funeral of his brother-in-law?',
    },
    {
      label: 'Forgot Ya\'aleh v\'Yavo Maariv? (Refuted)',
      mode: 'natural',
      text: 'If someone forgets Yaaleh VeYavo during Rosh Chodesh Maariv, must they repeat the Amidah?',
    },
    {
      label: 'Aggadah lookup (Bavli Index)',
      mode: 'natural',
      text: 'What does the Gemara say about Rabbi Akiva laughing when he saw a fox on the Temple Mount?',
    },
  ];

  const state = {
    view: 'overview',
    atlasScope: 'all',
    atlasSeder: 'All',
    atlasSearch: '',
    atlasSortKey: 'theorems',
    atlasSortDir: 'desc',
    thmSearch: '',
    thmKernel: 'ALL',
    thmTractate: 'ALL',
    thmRole: 'ALL',
    thmVotes: 'ALL',
    thmUniversal: false,
    thmPage: 1,
    checkerMode: 'natural',
    checkerBusy: false,
  };

  const charts = {};

  function fmt(n) {
    return Number(n).toLocaleString('en-US');
  }

  function esc(str) {
    return String(str)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
  }

  function highlightLean(src) {
    const escaped = esc(src);
    const kwRe = /\b(theorem|by|forall|fun|let|in|if|then|else|match|with|decide|simp|omega|rfl|exact|intro|cases|constructor|and|or|not|True|False)\b/g;
    const typeRe = /\b(Liability|Deontic|Authority|Status|MetaRules|Mitzvot|Shabbat|Kashrut|BerachotAndTefillah|Moed|FamilyStatus|CivilLaw|TempleAndPurity|EthicsAndNoahide|Nat|Int|Bool|Prop)\b/g;
    return escaped
      .replace(kwRe, '<span class="tok-kw">$1</span>')
      .replace(typeRe, '<span class="tok-type">$1</span>')
      .replace(/(∀|∃|→|↔|∧|∨|¬|≤|≥|≠|:=)/g, '<span class="tok-op">$1</span>');
  }

  function switchView(nextView) {
    state.view = nextView;
    document.querySelectorAll('.nav-tab').forEach((btn) => {
      btn.setAttribute('aria-selected', btn.dataset.view === nextView ? 'true' : 'false');
    });
    document.querySelectorAll('.view-panel').forEach((panel) => {
      panel.classList.toggle('active', panel.id === `panel-${nextView}`);
    });
    if (nextView === 'atlas') {
      renderTractateChart();
    }
    window.scrollTo({ top: 0, behavior: 'auto' });
  }

  function hydrateDynamicChrome(data) {
    const m = data.meta;
    const kCount = m.kernelCount || data.kernels.length;
    const brandMeta = document.getElementById('brand-meta-text');
    if (brandMeta) {
      brandMeta.textContent = `Lean ${m.leanVersion} · ${kCount} kernels · 0 sorry · ${fmt(m.totalTheoremsAll)} theorems`;
    }
    const navCount = document.getElementById('nav-thm-count');
    if (navCount) {
      navCount.textContent = fmt(m.layer2Theorems);
    }
    const rolesNote = document.getElementById('roles-chart-note');
    if (rolesNote) {
      rolesNote.textContent = `${fmt(m.layer2Theorems)} Layer 2 consensus theorems across ${m.consensusTractates}/37 tractates`;
    }
    const thmSub = document.getElementById('theorems-sub');
    if (thmSub) {
      thmSub.textContent = `Search across all ${fmt(m.layer2Theorems)} kernel-checked Layer 2 theorems, Sefaria citations, and verbatim Hebrew/Aramaic quotes`;
    }
    const footerStats = document.getElementById('footer-stats');
    if (footerStats) {
      footerStats.textContent = `Source corpus: William Davidson Talmud (Sefaria) · Verified under Lean ${m.leanVersion} (${kCount} kernels, ${m.leanFiles} modules, 0 sorry, $${m.totalCostUsd.toFixed(2)} total API run)`;
    }
  }

  function renderKPIs(data) {
    const m = data.meta;
    const kCount = m.kernelCount || data.kernels.length;
    const cards = [
      {
        label: 'Corpus Routed',
        value: `${m.inKernelPct ? m.inKernelPct.toFixed(1) : '92.6'}%`,
        detail: `${fmt(m.inKernelAmudim || 4952)}/${fmt(m.totalAmudim)} Bavli amudim across ${kCount} kernels`,
      },
      {
        label: 'Total Lean 4 Theorems',
        value: `${fmt(m.totalTheoremsAll)}`,
        detail: `${m.leanFiles} modules · 0 sorry · 0 custom axioms`,
        accent: true,
      },
      {
        label: 'Layer 2 Consensus',
        value: `${fmt(m.layer2Theorems)}`,
        detail: `${fmt(m.consensusAmudim)} amudim across ${m.consensusTractates}/37 tractates`,
      },
      {
        label: 'Compilation Rate',
        value: `${m.postRepairPct.toFixed(2)}%`,
        detail: `${m.firstPassPct}% first-pass across ${fmt(m.totalReadings)} readings`,
      },
      {
        label: 'Total Pipeline Cost',
        value: `$${m.totalCostUsd.toFixed(2)}`,
        detail: `$${m.routeCostUsd.toFixed(2)} routing + $${m.formaliseCostUsd.toFixed(2)} formalization`,
      },
    ];

    document.getElementById('kpi-strip').innerHTML = cards
      .map(
        (c) => `
      <div class="kpi-card ${c.accent ? 'kpi-card--accent' : ''}">
        <span class="kpi-label">${esc(c.label)}</span>
        <span class="kpi-value num">${esc(c.value)}</span>
        <span class="kpi-detail num">${esc(c.detail)}</span>
      </div>`,
      )
      .join('');
  }

  function renderKernelStrip(data) {
    const maxThms = Math.max(1, ...data.kernels.map((k) => k.theorems));
    document.getElementById('kernel-strip').innerHTML = data.kernels
      .map((k) => {
        const color = KERNEL_COLORS[k.kernel] || '#1c4b82';
        const pct = Math.round((k.theorems / maxThms) * 100);
        return `
          <button class="kernel-tile" style="--k-color: ${color};" data-open-kernel="${esc(k.kernel)}" type="button" title="${esc(KERNEL_DESCRIPTIONS[k.kernel] || k.kernel)}">
            <div class="kernel-tile-head">
              <span class="kernel-name">${esc(k.kernel)}</span>
              <span class="kernel-spread num">${k.tractates}/37 tr.</span>
            </div>
            <div class="kernel-nums">
              <span class="kernel-thms num">${fmt(k.theorems)}</span>
              <span class="kernel-sub num">thms &middot; ${k.consensusAmudim}/${k.candidates} (${k.yieldPct}%)</span>
            </div>
            <div class="kernel-bar-track" aria-hidden="true">
              <div class="kernel-bar-fill" style="width: ${pct}%;"></div>
            </div>
          </button>`;
      })
      .join('');

    document.querySelectorAll('[data-open-kernel]').forEach((btn) => {
      btn.addEventListener('click', () => {
        resetTheoremFilters();
        state.thmKernel = btn.dataset.openKernel;
        syncTheoremControls();
        renderTheorems();
        switchView('theorems');
      });
    });
  }

  function renderFindings(data) {
    const m = data.meta;
    const univPct = m.layer2Theorems ? ((m.universalTheorems / m.layer2Theorems) * 100).toFixed(1) : '0.0';
    const otherCnt = data.routingLabels.OtherHalakha || 0;
    const aggCnt = data.routingLabels.Aggadah || 0;
    const aggPct = ((aggCnt / m.totalAmudim) * 100).toFixed(1);

    const grid = document.getElementById('findings-grid');
    if (!grid) return;

    grid.innerHTML = `
      <article class="finding-card">
        <span class="finding-tag">Universal Laws</span>
        <h3 class="finding-title">${fmt(m.universalTheorems)} Universally Quantified (&forall;) Theorems</h3>
        <p class="finding-body">
          ${univPct}% of compiled Layer 2 theorems formalize general halakhic invariants quantified over all agents, foods, domains, or amounts rather than single ground cases.
        </p>
        <button class="finding-action" data-jump-universal="true">Browse ${fmt(m.universalTheorems)} &forall; theorems &rarr;</button>
      </article>

      <article class="finding-card">
        <span class="finding-tag">Whole-Halakha Coverage</span>
        <h3 class="finding-title">${m.inKernelPct ? m.inKernelPct.toFixed(1) : '92.6'}% of Bavli Mapped into 14 Kernels</h3>
        <p class="finding-body">
          Expanding from 5 to 14 decidable kernels cut unmodeled OtherHalakha from 3,591 amudim down to just ${fmt(otherCnt)} (1.0%), bringing ${m.consensusTractates}/37 Bavli tractates into verified Lean 4 theorems.
        </p>
        <button class="finding-action" data-jump-checker="true">Test Shabbat &amp; Kashrut live &rarr;</button>
      </article>

      <article class="finding-card">
        <span class="finding-tag">Closed-Kernel Honesty</span>
        <h3 class="finding-title">Strict Rejection + Track 2 Source Lookup</h3>
        <p class="finding-body">
          Only ${fmt(aggCnt)} amudim (${aggPct}%) are narrative Aggadah, and ${fmt(m.rejectedOutOfKernel)} in-domain amudim were cleanly rejected at consensus rather than forced into invalid proofs; out-of-kernel queries fall back to unproved full-text lookup.
        </p>
        <button class="finding-action" data-jump-atlas-sort="aggPct">Rank all 37 tractates by Aggadah &rarr;</button>
      </article>
    `;
  }

  function renderOverviewCharts(data) {
    if (typeof window.Chart === 'undefined') return;

    const fontFamily = "'General Sans', -apple-system, BlinkMacSystemFont, sans-serif";
    window.Chart.defaults.font.family = fontFamily;
    window.Chart.defaults.color = '#5a5347';
    window.Chart.defaults.animation = false;

    // Chart 1: Routing Candidates vs Consensus Yield across all 14 kernels + Aggadah + OtherHalakha
    const ctxRouting = document.getElementById('chart-routing');
    const kernelMap = Object.fromEntries(data.kernels.map((k) => [k.kernel, k]));
    const kernelOrder = [...data.kernels]
      .sort((a, b) => b.candidates - a.candidates)
      .map((k) => k.kernel);
    const labels = [...kernelOrder, 'Aggadah', 'OtherHalakha'];
    const consensusData = labels.map((l) => (kernelMap[l] ? kernelMap[l].consensusAmudim : 0));
    const nonConsensusData = labels.map((l) => {
      const total = data.routingLabels[l] || 0;
      const cons = kernelMap[l] ? kernelMap[l].consensusAmudim : 0;
      return Math.max(0, total - cons);
    });

    charts.routing = new window.Chart(ctxRouting, {
      type: 'bar',
      data: {
        labels,
        datasets: [
          {
            label: 'Consensus-Verified Amudim (Layer 2)',
            data: consensusData,
            backgroundColor: labels.map((l) => KERNEL_COLORS[l] || '#1c4b82'),
            borderRadius: 3,
          },
          {
            label: 'Non-Consensus / Narrative / Unmodeled Amudim',
            data: nonConsensusData,
            backgroundColor: labels.map((l) =>
              l === 'Aggadah' ? '#a4454f' : l === 'OtherHalakha' ? '#c8c1b4' : '#e2ddd1',
            ),
            borderRadius: 3,
          },
        ],
      },
      options: {
        indexAxis: 'y',
        responsive: true,
        maintainAspectRatio: false,
        scales: {
          x: {
            stacked: true,
            grid: { color: '#ece6da' },
            ticks: { callback: (v) => fmt(v) },
          },
          y: {
            stacked: true,
            grid: { display: false },
            ticks: { font: { size: 11 } },
          },
        },
        plugins: {
          legend: {
            position: 'bottom',
            labels: { boxWidth: 12, usePointStyle: true, pointStyle: 'rectRounded' },
          },
          tooltip: {
            callbacks: {
              afterBody: (items) => {
                const lbl = items[0].label;
                const k = kernelMap[lbl];
                if (!k) return '';
                return `Yield: ${k.consensusAmudim}/${k.candidates} (${k.yieldPct}%) -> ${fmt(k.theorems)} Lean theorems`;
              },
            },
          },
        },
        onClick: (_, elements) => {
          if (!elements.length) return;
          const lbl = labels[elements[0].index];
          if (kernelMap[lbl]) {
            resetTheoremFilters();
            state.thmKernel = lbl;
            syncTheoremControls();
            renderTheorems();
            switchView('theorems');
          }
        },
      },
    });

    // Chart 2: Dialectical roles across verified theorems
    const ctxRoles = document.getElementById('chart-roles');
    const roleOrder = Object.keys(data.roles).sort((a, b) => (data.roles[b] || 0) - (data.roles[a] || 0));
    const roleCounts = roleOrder.map((r) => data.roles[r] || 0);
    const rolePalette = ['#1c4b82', '#2f6b43', '#b55228', '#6e3a6b', '#9c6f18', '#5a5347', '#1d6f8a'];

    charts.roles = new window.Chart(ctxRoles, {
      type: 'bar',
      data: {
        labels: roleOrder,
        datasets: [
          {
            label: 'Compiled Theorems',
            data: roleCounts,
            backgroundColor: roleOrder.map((_, idx) => rolePalette[idx % rolePalette.length]),
            borderRadius: 5,
          },
        ],
      },
      options: {
        responsive: true,
        maintainAspectRatio: false,
        scales: {
          x: { grid: { display: false } },
          y: { grid: { color: '#ece6da' }, beginAtZero: true },
        },
        plugins: {
          legend: { display: false },
          tooltip: {
            callbacks: {
              label: (ctx) => `${fmt(ctx.parsed.y)} theorems (${((ctx.parsed.y / Math.max(1, data.meta.layer2Theorems)) * 100).toFixed(1)}%)`,
            },
          },
        },
        onClick: (_, elements) => {
          if (!elements.length) return;
          resetTheoremFilters();
          state.thmRole = roleOrder[elements[0].index];
          syncTheoremControls();
          renderTheorems();
          switchView('theorems');
        },
      },
    });
  }

  function renderScopePills() {
    const container = document.getElementById('scope-pills');
    if (!container) return;
    container.innerHTML = SCOPE_OPTIONS.map(
      (opt) => `
      <button class="filter-pill" type="button" data-scope="${esc(opt.key)}" aria-pressed="${state.atlasScope === opt.key ? 'true' : 'false'}">
        ${esc(opt.label)}
      </button>`,
    ).join('');

    container.querySelectorAll('.filter-pill').forEach((btn) => {
      btn.addEventListener('click', () => {
        state.atlasScope = btn.dataset.scope;
        container.querySelectorAll('.filter-pill').forEach((b) => {
          b.setAttribute('aria-pressed', b.dataset.scope === state.atlasScope ? 'true' : 'false');
        });
        renderAtlasTable();
      });
    });
  }

  function renderSederPills() {
    const container = document.getElementById('seder-pills');
    const data = window.TALMUD_DATA;
    container.innerHTML = SEDER_ORDER.map((s) => {
      const cnt = s === 'All' ? data.tractates.length : data.tractates.filter((t) => t.seder === s).length;
      return `
      <button class="filter-pill" type="button" data-seder="${esc(s)}" aria-pressed="${state.atlasSeder === s ? 'true' : 'false'}">
        ${esc(s)} (${cnt})
      </button>`;
    }).join('');

    container.querySelectorAll('.filter-pill').forEach((btn) => {
      btn.addEventListener('click', () => {
        state.atlasSeder = btn.dataset.seder;
        container.querySelectorAll('.filter-pill').forEach((b) => {
          b.setAttribute('aria-pressed', b.dataset.seder === state.atlasSeder ? 'true' : 'false');
        });
        renderTractateChart();
        renderAtlasTable();
      });
    });
  }

  function renderTractateChart() {
    if (typeof window.Chart === 'undefined') return;
    const data = window.TALMUD_DATA;
    const thmsByTrKernel = {};
    data.theorems.forEach((t) => {
      if (!thmsByTrKernel[t.tr]) thmsByTrKernel[t.tr] = {};
      thmsByTrKernel[t.tr][t.k] = (thmsByTrKernel[t.tr][t.k] || 0) + 1;
    });

    const bavliList = data.tractates
      .filter((t) => t.hasBavli && (state.atlasSeder === 'All' || t.seder === state.atlasSeder))
      .sort((a, b) => b.theorems - a.theorems || a.order - b.order);

    const titleEl = document.getElementById('atlas-chart-title');
    if (titleEl) {
      const noun = bavliList.length === 1 ? 'Bavli Tractate' : 'Bavli Tractates';
      titleEl.textContent =
        state.atlasSeder === 'All'
          ? `Compiled Layer 2 Theorems Across All ${bavliList.length} ${noun}`
          : `Compiled Layer 2 Theorems in Seder ${state.atlasSeder} (${bavliList.length} ${noun})`;
    }

    const kernels = data.kernels.map((k) => k.kernel);
    const ctx = document.getElementById('chart-tractates');
    if (charts.tractates) {
      charts.tractates.destroy();
    }

    charts.tractates = new window.Chart(ctx, {
      type: 'bar',
      data: {
        labels: bavliList.map((t) => t.title),
        datasets: kernels.map((k) => ({
          label: k,
          data: bavliList.map((t) => (thmsByTrKernel[t.title] && thmsByTrKernel[t.title][k]) || 0),
          backgroundColor: KERNEL_COLORS[k] || '#1c4b82',
          borderRadius: 1,
          maxBarThickness: 56,
        })),
      },
      options: {
        responsive: true,
        maintainAspectRatio: false,
        scales: {
          x: {
            stacked: true,
            grid: { display: false },
            ticks: { autoSkip: false, maxRotation: 50, minRotation: 40, font: { size: 11 } },
          },
          y: {
            stacked: true,
            grid: { color: '#ece6da' },
            beginAtZero: true,
          },
        },
        plugins: {
          legend: {
            position: 'bottom',
            labels: { boxWidth: 10, padding: 10, font: { size: 11 }, usePointStyle: true, pointStyle: 'rectRounded' },
          },
        },
        onClick: (_, elements) => {
          if (!elements.length) return;
          const tr = bavliList[elements[0].index].title;
          resetTheoremFilters();
          state.thmTractate = tr;
          syncTheoremControls();
          renderTheorems();
          switchView('theorems');
        },
      },
    });
  }

  function renderAtlasTable() {
    const data = window.TALMUD_DATA;
    const q = state.atlasSearch.trim().toLowerCase();

    const rows = data.tractates
      .map((t) => ({
        ...t,
        aggPct: t.amudim ? (t.aggadah / t.amudim) * 100 : -1,
      }))
      .filter((t) => {
        if (state.atlasScope === 'bavli' && !t.hasBavli) return false;
        if (state.atlasScope === 'mishnah' && t.hasBavli) return false;
        if (state.atlasSeder !== 'All' && t.seder !== state.atlasSeder) return false;
        if (q && !t.title.toLowerCase().includes(q) && !t.he.includes(q) && !t.seder.toLowerCase().includes(q)) {
          return false;
        }
        return true;
      });

    const dir = state.atlasSortDir === 'asc' ? 1 : -1;
    rows.sort((a, b) => {
      const av = a[state.atlasSortKey];
      const bv = b[state.atlasSortKey];
      if (typeof av === 'string') return av.localeCompare(bv) * dir;
      if (av !== bv) return (av - bv) * dir;
      return a.order - b.order;
    });

    const tbody = document.getElementById('atlas-tbody');
    if (!rows.length) {
      tbody.innerHTML = '<tr><td colspan="11" style="text-align:center; padding: 2rem; color: var(--color-text-muted);">No matching tractates found.</td></tr>';
      return;
    }

    tbody.innerHTML = rows
      .map((t) => {
        if (!t.hasBavli) {
          return `
          <tr>
            <td class="num" style="color: var(--color-text-faint);">${t.order}</td>
            <td>
              <div class="tr-name-cell">
                <span class="tr-en">${esc(t.title)}</span>
                <span class="tr-he" dir="rtl">${esc(t.he)}</span>
              </div>
            </td>
            <td><span class="seder-badge">${esc(t.seder)}</span></td>
            <td class="num-col num">${fmt(t.mishnayot)} <span style="color:var(--color-text-faint); font-size:0.75rem;">(${t.mishnahChapters} ch)</span></td>
            <td class="num-col num" style="color: var(--color-text-faint);">--</td>
            <td class="num-col num" style="color: var(--color-text-faint);">--</td>
            <td class="num-col num" style="color: var(--color-text-faint);">--</td>
            <td class="num-col num" style="color: var(--color-text-faint);">--</td>
            <td class="num-col"><span class="seder-badge">Mishnah only</span></td>
            <td class="num-col num" style="color: var(--color-text-faint);">No Bavli</td>
            <td class="num-col num"><span class="drill-chip drill-chip--muted">Index</span></td>
          </tr>`;
        }
        const l2Pct = t.amudim ? (t.candidates / t.amudim) * 100 : 0;
        const aggPct = Math.max(0, t.aggPct);
        const otherPct = Math.max(0, 100 - l2Pct - aggPct);
        return `
          <tr class="clickable-row" data-open-tractate="${esc(t.title)}">
            <td class="num" style="color: var(--color-text-faint);">${t.order}</td>
            <td>
              <div class="tr-name-cell">
                <span class="tr-en">${esc(t.title)}</span>
                <span class="tr-he" dir="rtl">${esc(t.he)}</span>
              </div>
            </td>
            <td><span class="seder-badge">${esc(t.seder)}</span></td>
            <td class="num-col num">${fmt(t.mishnayot)}</td>
            <td class="num-col num">${fmt(t.amudim)}</td>
            <td class="num-col num">${fmt(t.teiku)}</td>
            <td class="num-col num">${fmt(t.teyuvta)}</td>
            <td class="num-col num">${aggPct.toFixed(1)}%</td>
            <td class="num-col">
              <div class="comp-bar" title="14-kernel routed: ${l2Pct.toFixed(1)}% | Other Halakha: ${otherPct.toFixed(1)}% | Aggadah: ${aggPct.toFixed(1)}%">
                <span class="comp-seg-l2" style="width:${l2Pct.toFixed(1)}%"></span>
                <span class="comp-seg-other" style="width:${otherPct.toFixed(1)}%"></span>
                <span class="comp-seg-agg" style="width:${aggPct.toFixed(1)}%"></span>
              </div>
            </td>
            <td class="num-col num">${t.consensusAmudim}/${t.candidates}</td>
            <td class="num-col num">
              <span class="drill-chip ${t.theorems > 0 ? '' : 'drill-chip--muted'}">${fmt(t.theorems)}</span>
            </td>
          </tr>`;
      })
      .join('');

    tbody.querySelectorAll('[data-open-tractate]').forEach((row) => {
      row.addEventListener('click', () => {
        resetTheoremFilters();
        state.thmTractate = row.dataset.openTractate;
        syncTheoremControls();
        renderTheorems();
        switchView('theorems');
      });
    });
  }

  function populateDropdowns(data) {
    // 1. Kernel dropdown in Theorem Explorer
    const kSel = document.getElementById('thm-kernel');
    kSel.innerHTML = `<option value="ALL">All ${data.kernels.length} Kernels</option>`;
    data.kernels.forEach((k) => {
      const opt = document.createElement('option');
      opt.value = k.kernel;
      opt.textContent = `${k.kernel} (${fmt(k.theorems)})`;
      kSel.appendChild(opt);
    });

    // 2. Tractate dropdown in Theorem Explorer
    const trSel = document.getElementById('thm-tractate');
    trSel.innerHTML = '<option value="ALL">All 37 Bavli Tractates</option>';
    const bavliAll = data.tractates
      .filter((t) => t.hasBavli)
      .sort((a, b) => b.theorems - a.theorems || a.order - b.order);
    bavliAll.forEach((t) => {
      const opt = document.createElement('option');
      opt.value = t.title;
      opt.textContent = `${t.title} (${fmt(t.theorems)})`;
      trSel.appendChild(opt);
    });

    // 3. Role dropdown in Theorem Explorer
    const rSel = document.getElementById('thm-role');
    rSel.innerHTML = '<option value="ALL">All Roles</option>';
    Object.entries(data.roles)
      .sort((a, b) => b[1] - a[1])
      .forEach(([role, cnt]) => {
        const opt = document.createElement('option');
        opt.value = role;
        opt.textContent = `${role} (${fmt(cnt)})`;
        rSel.appendChild(opt);
      });

    // 4. Direct Lean 4 Kernel dropdown in Checker
    const ckSel = document.getElementById('checker-kernel');
    if (ckSel) {
      ckSel.innerHTML = '';
      Object.keys(KERNEL_DESCRIPTIONS).forEach((k) => {
        const opt = document.createElement('option');
        opt.value = k;
        opt.textContent = `${k} (${KERNEL_DESCRIPTIONS[k].split(',')[0]})`;
        ckSel.appendChild(opt);
      });
    }
  }

  function resetTheoremFilters() {
    state.thmSearch = '';
    state.thmKernel = 'ALL';
    state.thmTractate = 'ALL';
    state.thmRole = 'ALL';
    state.thmVotes = 'ALL';
    state.thmUniversal = false;
    state.thmPage = 1;
  }

  function syncTheoremControls() {
    document.getElementById('thm-search').value = state.thmSearch;
    document.getElementById('thm-kernel').value = state.thmKernel;
    document.getElementById('thm-tractate').value = state.thmTractate;
    document.getElementById('thm-role').value = state.thmRole;
    document.getElementById('thm-votes').value = state.thmVotes;
    document.getElementById('thm-universal').checked = state.thmUniversal;
  }

  function getFilteredTheorems() {
    const q = state.thmSearch.trim().toLowerCase();
    return window.TALMUD_DATA.theorems.filter((t) => {
      if (state.thmKernel !== 'ALL' && t.k !== state.thmKernel) return false;
      if (state.thmTractate !== 'ALL' && t.tr !== state.thmTractate) return false;
      if (state.thmRole !== 'ALL' && t.r !== state.thmRole) return false;
      if (state.thmUniversal && !t.u) return false;
      if (state.thmVotes === '3' && t.av !== 3) return false;
      if (state.thmVotes === '2' && t.av !== 2) return false;
      if (state.thmVotes === 'exact' && t.sv < 2) return false;
      if (q) {
        const hay = `${t.tr} ${t.daf} ${t.ref} ${t.n} ${t.s} ${t.q}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });
  }

  function copyLeanSnippet(btn, snippet) {
    const markCopied = () => {
      const prev = btn.textContent;
      btn.textContent = 'Copied';
      setTimeout(() => {
        btn.textContent = prev;
      }, 1400);
    };

    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(snippet).then(markCopied).catch(() => {
        fallbackCopy(snippet, markCopied);
      });
    } else {
      fallbackCopy(snippet, markCopied);
    }
  }

  function fallbackCopy(text, onDone) {
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.setAttribute('readonly', '');
    ta.style.position = 'fixed';
    ta.style.opacity = '0';
    document.body.appendChild(ta);
    ta.select();
    try {
      document.execCommand('copy');
      onDone();
    } catch {
      // keep manual selection available in code block
    }
    document.body.removeChild(ta);
  }

  function formatLeanTheorem(t) {
    const proof = String(t.p || '').trim();
    if (/^by\b/.test(proof)) {
      return `theorem ${t.n} :\n    ${t.s} :=\n  ${proof}`;
    }
    return `theorem ${t.n} :\n    ${t.s} := by\n  ${proof}`;
  }

  function renderTheorems() {
    const filtered = getFilteredTheorems();
    const total = filtered.length;
    const totalPages = Math.max(1, Math.ceil(total / PAGE_SIZE));
    if (state.thmPage > totalPages) state.thmPage = totalPages;

    const start = (state.thmPage - 1) * PAGE_SIZE;
    const slice = filtered.slice(start, start + PAGE_SIZE);

    document.getElementById('thm-result-summary').textContent =
      `Showing ${fmt(total)} of ${fmt(window.TALMUD_DATA.theorems.length)} compiled Layer 2 theorems`;
    document.getElementById('thm-page-summary').textContent =
      total > 0 ? `Items ${fmt(start + 1)}-${fmt(Math.min(start + PAGE_SIZE, total))}` : '';

    const listEl = document.getElementById('thm-list');
    if (!slice.length) {
      let emptyMsg = 'No theorems match the active filters. Reset filters or broaden your search query.';
      if (state.thmTractate !== 'ALL' && state.thmKernel === 'ALL' && !state.thmSearch.trim() && state.thmRole === 'ALL' && state.thmVotes === 'ALL' && !state.thmUniversal) {
        const trRow = window.TALMUD_DATA.tractates.find((r) => r.title === state.thmTractate);
        if (trRow && trRow.theorems === 0) {
          emptyMsg = `${trRow.title} (${trRow.amudim} amudim, ${trRow.mishnayot} mishnayot) is verified in Layer 1 and routed ${trRow.candidates} candidate amudim to Layer 2, but 0 reached consensus inside the 14 closed semantic kernels.`;
        }
      }
      listEl.innerHTML = `
        <div class="empty-state">
          <p>${esc(emptyMsg)}</p>
        </div>`;
    } else {
      listEl.innerHTML = slice
        .map((t) => {
          const color = KERNEL_COLORS[t.k] || '#1c4b82';
          const fullLean = formatLeanTheorem(t);
          const voteLabel = t.sv >= 2 ? `${t.av}/3 · ${t.sv}/3 exact` : `${t.av}/3 consensus`;
          return `
            <article class="theorem-card" style="--k-color: ${color};">
              <div class="thm-top">
                <div class="thm-meta-left">
                  <span class="thm-ref">${esc(t.ref)}</span>
                  <span class="badge badge-kernel">${esc(t.k)}</span>
                  <span class="badge badge-role">${esc(t.r)}</span>
                  <span class="badge badge-vote num">${esc(voteLabel)}</span>
                  ${t.u ? '<span class="badge badge-univ">&forall; universal</span>' : ''}
                </div>
                <button class="copy-btn" type="button" data-copy-idx="${t.i}">Copy Lean</button>
              </div>
              <div class="thm-body">
                <div class="hebrew-quote-box">
                  <div class="quote-caption">Verbatim Gemara Source (${esc(t.tr)} ${esc(t.daf)})</div>
                  <p class="hebrew-text" dir="rtl" lang="he">${esc(t.q)}</p>
                </div>
                <div class="lean-code-box">
                  <pre class="lean-code"><code>${highlightLean(fullLean)}</code></pre>
                </div>
              </div>
            </article>`;
        })
        .join('');

      listEl.querySelectorAll('[data-copy-idx]').forEach((btn) => {
        btn.addEventListener('click', () => {
          const item = window.TALMUD_DATA.theorems[Number(btn.dataset.copyIdx)];
          if (!item) return;
          const snippet = `-- ${item.ref} (${item.k}, ${item.r})\n${formatLeanTheorem(item)}`;
          copyLeanSnippet(btn, snippet);
        });
      });
    }

    document.getElementById('thm-prev').disabled = state.thmPage <= 1;
    document.getElementById('thm-next').disabled = state.thmPage >= totalPages;
    document.getElementById('thm-page-indicator').textContent = `Page ${state.thmPage} of ${totalPages}`;
  }

  function wireEvents() {
    document.querySelectorAll('.nav-tab').forEach((btn) => {
      btn.addEventListener('click', () => switchView(btn.dataset.view));
    });

    // Overview quick jumps
    const jumpUniv = document.querySelector('[data-jump-universal]');
    if (jumpUniv) {
      jumpUniv.addEventListener('click', () => {
        resetTheoremFilters();
        state.thmUniversal = true;
        syncTheoremControls();
        renderTheorems();
        switchView('theorems');
      });
    }

    const jumpChecker = document.querySelector('[data-jump-checker]');
    if (jumpChecker) {
      jumpChecker.addEventListener('click', () => {
        switchView('checker');
      });
    }

    const jumpSort = document.querySelector('[data-jump-atlas-sort]');
    if (jumpSort) {
      jumpSort.addEventListener('click', () => {
        state.atlasSeder = 'All';
        state.atlasSortKey = jumpSort.dataset.jumpAtlasSort;
        state.atlasSortDir = 'desc';
        updateSortIndicators();
        renderSederPills();
        renderAtlasTable();
        switchView('atlas');
      });
    }

    // Atlas search & sort
    document.getElementById('atlas-search').addEventListener('input', (e) => {
      state.atlasSearch = e.target.value;
      renderAtlasTable();
    });

    document.querySelectorAll('#atlas-table .sort-btn').forEach((btn) => {
      btn.addEventListener('click', () => {
        const key = btn.dataset.sort;
        if (state.atlasSortKey === key) {
          state.atlasSortDir = state.atlasSortDir === 'desc' ? 'asc' : 'desc';
        } else {
          state.atlasSortKey = key;
          state.atlasSortDir = key === 'title' || key === 'seder' || key === 'order' ? 'asc' : 'desc';
        }
        updateSortIndicators();
        renderAtlasTable();
      });
    });

    // Theorem filters
    document.getElementById('thm-search').addEventListener('input', (e) => {
      state.thmSearch = e.target.value;
      state.thmPage = 1;
      renderTheorems();
    });

    document.getElementById('thm-kernel').addEventListener('change', (e) => {
      state.thmKernel = e.target.value;
      state.thmPage = 1;
      renderTheorems();
    });

    document.getElementById('thm-tractate').addEventListener('change', (e) => {
      state.thmTractate = e.target.value;
      state.thmPage = 1;
      renderTheorems();
    });

    document.getElementById('thm-role').addEventListener('change', (e) => {
      state.thmRole = e.target.value;
      state.thmPage = 1;
      renderTheorems();
    });

    document.getElementById('thm-votes').addEventListener('change', (e) => {
      state.thmVotes = e.target.value;
      state.thmPage = 1;
      renderTheorems();
    });

    document.getElementById('thm-universal').addEventListener('change', (e) => {
      state.thmUniversal = e.target.checked;
      state.thmPage = 1;
      renderTheorems();
    });

    document.getElementById('thm-reset').addEventListener('click', () => {
      resetTheoremFilters();
      syncTheoremControls();
      renderTheorems();
    });

    document.getElementById('thm-prev').addEventListener('click', () => {
      if (state.thmPage > 1) {
        state.thmPage -= 1;
        renderTheorems();
        window.scrollTo({ top: 0, behavior: 'smooth' });
      }
    });

    document.getElementById('thm-next').addEventListener('click', () => {
      state.thmPage += 1;
      renderTheorems();
      window.scrollTo({ top: 0, behavior: 'smooth' });
    });
  }

  function updateSortIndicators() {
    document.querySelectorAll('#atlas-table .sort-btn').forEach((btn) => {
      btn.setAttribute('data-active', btn.dataset.sort === state.atlasSortKey ? 'true' : 'false');
    });
  }

  function setCheckerMode(mode) {
    state.checkerMode = mode;
    document.querySelectorAll('.mode-btn').forEach((btn) => {
      btn.setAttribute('aria-pressed', btn.dataset.mode === mode ? 'true' : 'false');
    });
    const kernelWrap = document.getElementById('checker-kernel-wrap');
    const textarea = document.getElementById('checker-input');
    const hint = document.getElementById('checker-hint');
    if (mode === 'lean') {
      kernelWrap.hidden = false;
      textarea.classList.add('checker-textarea--mono');
      textarea.placeholder =
        'evaluateFoodKosher plainWater = .kosherPareve';
      hint.innerHTML =
        'Runs directly in Lean 4.36.0 against <code>Talmud.Semantics.&lt;Kernel&gt;</code> with zero LLM calls';
    } else {
      kernelWrap.hidden = true;
      textarea.classList.remove('checker-textarea--mono');
      textarea.placeholder =
        'Ask any halakhic question or state a claim (e.g., Is plain water kosher? Can you carry on Shabbat from a private to a public domain?)';
      hint.innerHTML =
        'Translates into Lean 4 across 14 kernels and tests both P and &not;P with <code>decide +kernel</code> (0 sorry)';
    }
  }

  function renderCheckerExamples() {
    const wrap = document.getElementById('checker-examples');
    if (!wrap) return;
    wrap.innerHTML = CHECKER_EXAMPLES.map(
      (ex, idx) =>
        `<button type="button" class="example-chip" data-example-idx="${idx}">${esc(ex.label)}</button>`,
    ).join('');

    wrap.querySelectorAll('[data-example-idx]').forEach((btn) => {
      btn.addEventListener('click', () => {
        const ex = CHECKER_EXAMPLES[Number(btn.dataset.exampleIdx)];
        if (!ex) return;
        setCheckerMode(ex.mode);
        document.getElementById('checker-input').value = ex.text;
        runStatementCheck();
      });
    });
  }

  function renderCheckerResult(res) {
    const outEl = document.getElementById('checker-result');
    const verdictMeta = {
      PROVED: { color: '#2f6b43', label: 'Proved by Lean 4.36.0 (Closed Kernel)' },
      REFUTED: { color: '#a4454f', label: 'Refuted by Lean 4.36.0 (Closed Kernel)' },
      PROVED_DYNAMIC: { color: '#1d6f8a', label: 'Proved by Lean 4.36.0 (Dynamic Halakhic Model)' },
      REFUTED_DYNAMIC: { color: '#a4454f', label: 'Refuted by Lean 4.36.0 (Dynamic Halakhic Model)' },
      OUT_OF_KERNEL: { color: '#5a5347', label: 'Source-Grounded Answer (Bavli Index)' },
      UNDECIDED: { color: '#9c6f18', label: 'Undecided / Compiler Diagnostic' },
    }[res.verdict] || { color: '#1c4b82', label: res.verdict };

    const isDynamic = res.tier === 'dynamic_lean' || res.verdict === 'PROVED_DYNAMIC' || res.verdict === 'REFUTED_DYNAMIC';
    const isClosedKernel = !isDynamic && res.kernel && KERNEL_COLORS[res.kernel];
    const codeBlock = res.lean_code_verified || res.lean_proposition;
    const timingText =
      res.lean_elapsed_ms > 0 ? `Lean 4 runtime: ${fmt(res.lean_elapsed_ms)} ms` : 'Source lookup only';

    const relatedHtml =
      res.related_theorems && res.related_theorems.length
        ? `
          <h3 class="related-heading">Closest Compiled Corpus Theorems (${res.related_theorems.length})</h3>
          <div class="theorem-list">
            ${res.related_theorems
              .map((t) => {
                const kColor = KERNEL_COLORS[t.kernel] || '#1c4b82';
                const proof = String(t.lean_proof || '').trim();
                const fullLean = /^by\b/.test(proof)
                  ? `theorem ${t.theorem_name} :\n    ${t.lean_statement} :=\n  ${proof}`
                  : `theorem ${t.theorem_name} :\n    ${t.lean_statement} := by\n  ${proof}`;
                return `
                  <article class="theorem-card" style="--k-color: ${kColor};">
                    <div class="thm-top">
                      <div class="thm-meta-left">
                        <span class="thm-ref">${esc(t.ref)}</span>
                        <span class="badge badge-kernel">${esc(t.kernel)}</span>
                        <span class="badge badge-role">${esc(t.role)}</span>
                        <span class="badge badge-vote num">${t.votes}/3 consensus</span>
                      </div>
                    </div>
                    <div class="thm-body">
                      <div class="hebrew-quote-box">
                        <div class="quote-caption">Verbatim Gemara Source (${esc(t.tractate)} ${esc(t.daf)})</div>
                        <p class="hebrew-text" dir="rtl" lang="he">${esc(t.quote)}</p>
                      </div>
                      <div class="lean-code-box">
                        <pre class="lean-code"><code>${highlightLean(fullLean)}</code></pre>
                      </div>
                    </div>
                  </article>`;
              })
              .join('')}
          </div>`
        : '';

    const passagesHtml =
      res.source_passages && res.source_passages.length
        ? `
          <h3 class="related-heading">
            Verbatim Bavli Source Passages (${res.source_passages.length})
            <span class="badge-unproved">81,793-Segment Bavli Index</span>
          </h3>
          <div class="source-passage-list">
            ${res.source_passages
              .map(
                (p) => `
                  <article class="source-passage-card">
                    <div class="source-passage-head">
                      <span class="thm-ref">${esc(p.ref)}</span>
                      <span class="badge badge-role">${esc(p.tractate)}</span>
                    </div>
                    <p class="hebrew-text" dir="rtl" lang="he">${esc(p.text)}</p>
                  </article>`,
              )
              .join('')}
          </div>`
        : '';

    outEl.innerHTML = `
      <article class="verdict-card" style="--v-color: ${verdictMeta.color};">
        <div class="verdict-head">
          <div class="verdict-title-group">
            <span class="verdict-pill">${esc(verdictMeta.label)}</span>
            ${res.kernel ? `<span class="badge badge-kernel" style="--k-color: ${KERNEL_COLORS[res.kernel] || '#1c4b82'}">${esc(res.kernel)}</span>` : ''}
            ${isDynamic ? '<span class="badge-unproved">Tier 2 · On-Demand Model</span>' : ''}
            <span class="verdict-meta num">${esc(timingText)}</span>
          </div>
          <div class="verdict-actions">
            ${codeBlock ? '<button id="checker-copy-lean" class="copy-btn" type="button">Copy Lean</button>' : ''}
            ${res.lean_proposition && isClosedKernel ? '<button id="checker-edit-lean" class="copy-btn" type="button">Edit in Direct Lean 4</button>' : ''}
          </div>
        </div>

        <p class="verdict-explanation">${esc(res.explanation || '')}</p>

        ${
          codeBlock
            ? `<div class="lean-code-box">
                 <pre class="lean-code"><code>${highlightLean(codeBlock)}</code></pre>
               </div>`
            : ''
        }

        ${res.compiler_output ? `<div class="compiler-log">${esc(res.compiler_output)}</div>` : ''}
      </article>
      ${passagesHtml}
      ${relatedHtml}`;

    outEl.hidden = false;

    const copyBtn = document.getElementById('checker-copy-lean');
    if (copyBtn && codeBlock) {
      copyBtn.addEventListener('click', () => {
        const snippet = isClosedKernel
          ? `import Talmud.Semantics.${res.kernel}\nopen Talmud.Semantics.${res.kernel}\n\n${codeBlock}`
          : codeBlock;
        copyLeanSnippet(copyBtn, snippet);
      });
    }

    const editBtn = document.getElementById('checker-edit-lean');
    if (editBtn && res.lean_proposition && isClosedKernel) {
      editBtn.addEventListener('click', () => {
        setCheckerMode('lean');
        document.getElementById('checker-kernel').value = res.kernel;
        document.getElementById('checker-input').value = res.lean_proposition;
        document.getElementById('checker-input').focus();
      });
    }
  }

  async function runStatementCheck() {
    if (state.checkerBusy) return;
    const input = document.getElementById('checker-input');
    const statement = input.value.trim();
    const errEl = document.getElementById('checker-error');
    const loadEl = document.getElementById('checker-loading');
    const outEl = document.getElementById('checker-result');
    const submitBtn = document.getElementById('checker-submit');

    errEl.hidden = true;
    if (!statement) {
      errEl.textContent = 'Enter a halakhic statement, question, or Lean 4 proposition to check.';
      errEl.hidden = false;
      return;
    }

    state.checkerBusy = true;
    submitBtn.disabled = true;
    loadEl.hidden = false;
    document.getElementById('checker-loading-text').textContent =
      state.checkerMode === 'lean'
        ? 'Compiling proposition directly in Lean 4.36.0...'
        : 'Translating statement across 14 Lean 4 kernels and running live verification...';

    try {
      const apiBase = getApiBase();
      if (!apiBase) {
        renderCheckerResult(runStaticCorpusLookup(statement));
        return;
      }
      const payload = {
        statement,
        mode: state.checkerMode,
        kernel: state.checkerMode === 'lean' ? document.getElementById('checker-kernel').value : null,
      };
      const resp = await fetch(`${apiBase}/api/check`, {
        method: 'POST',
        credentials: 'same-origin',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(payload),
      });
      const body = await resp.json().catch(() => ({}));
      if (!resp.ok) {
        throw new Error(body.detail || `Server returned HTTP ${resp.status}`);
      }
      renderCheckerResult(body);
    } catch (err) {
      outEl.hidden = true;
      errEl.textContent = `Check failed: ${err.message || err}`;
      errEl.hidden = false;
    } finally {
      state.checkerBusy = false;
      submitBtn.disabled = false;
      loadEl.hidden = true;
    }
  }

  function wireCheckerEvents() {
    renderCheckerExamples();
    if (isStaticHosting()) {
      const badge = document.getElementById('checker-backend-status');
      if (badge) badge.textContent = 'Static Explorer · 3,184 Compiled Theorems';
    }

    document.querySelectorAll('.mode-btn').forEach((btn) => {
      btn.addEventListener('click', () => setCheckerMode(btn.dataset.mode));
    });

    const form = document.getElementById('checker-form');
    if (form) {
      form.addEventListener('submit', (e) => {
        e.preventDefault();
        runStatementCheck();
      });
    }

    const input = document.getElementById('checker-input');
    if (input) {
      input.addEventListener('keydown', (e) => {
        if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
          e.preventDefault();
          runStatementCheck();
        }
      });
    }
  }

  function init() {
    const data = window.TALMUD_DATA;
    if (!data) return;

    hydrateDynamicChrome(data);
    renderKPIs(data);
    renderKernelStrip(data);
    renderFindings(data);
    renderOverviewCharts(data);
    renderScopePills();
    renderSederPills();
    renderAtlasTable();
    populateDropdowns(data);
    renderTheorems();
    wireEvents();
    wireCheckerEvents();
    window.appReady = true;
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', init);
  } else {
    init();
  }
})();
