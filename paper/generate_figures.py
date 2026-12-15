import json, re
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

# Match Bernardo Aceituno's ICML color system
TEAL = '#175C69'
TEAL_LIGHT = '#4A8E9B'
TEAL_PALE = '#D3E5E8'
TERRA = '#C8523B'
TERRA_LIGHT = '#E08E7D'
SLATE = '#4A5568'
SLATE_LIGHT = '#CBD5E0'
OCHRE = '#B07D2B'
SAGE = '#3B6E52'
PLUM = '#6E4570'

plt.rcParams.update({
    'font.family': 'sans-serif',
    'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    'font.size': 8.5,
    'axes.titlesize': 9.2,
    'axes.titleweight': 'bold',
    'axes.labelsize': 8.2,
    'xtick.labelsize': 7.4,
    'ytick.labelsize': 7.4,
    'legend.fontsize': 7.2,
    'axes.edgecolor': '#CBD5E0',
    'axes.linewidth': 0.8,
    'pdf.fonttype': 42,
    'ps.fonttype': 42,
})

raw = open('/home/user/workspace/lean-talmud-ui/data.js').read()
m = re.search(r'window\.TALMUD_DATA\s*=\s*(\{.*\});?\s*$', raw, re.S)
data = json.loads(m.group(1))

# =========================================================================
# FIGURE 3: 14-Kernel Routing vs Consensus Yield + Dialectical Roles
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.0), gridspec_kw={'width_ratios': [1.28, 1.08]})

kernels = sorted(data['kernels'], key=lambda k: k['theorems'])
names = [k['kernel'].replace('BerachotAndTefillah', 'Berachot & Tefillah')
                    .replace('TempleAndPurity', 'Temple & Purity')
                    .replace('EthicsAndNoahide', 'Ethics & Noahide')
                    .replace('FamilyStatus', 'Family Status')
                    .replace('CivilLaw', 'Civil Law')
                    .replace('MetaRules', 'Meta-Rules') for k in kernels]
cands = [k['candidates'] for k in kernels]
cons = [k['consensusAmudim'] for k in kernels]
thms = [k['theorems'] for k in kernels]
y = np.arange(len(kernels))

ax1.barh(y, cands, height=0.68, color=SLATE_LIGHT, edgecolor='none', label='Routed candidates (4,952)')
ax1.barh(y, cons, height=0.68, color=TEAL, edgecolor='none', label='Consensus amudim (1,095)')
for i, (c, co, t) in enumerate(zip(cands, cons, thms)):
    ax1.text(c + 18, i, f'{t} ({100*co/c:.0f}%)', va='center', ha='left', fontsize=6.6, color='#2D3748')

ax1.set_yticks(y)
ax1.set_yticklabels(names, fontsize=7.2)
ax1.set_xlim(0, 1460)
ax1.set_xlabel('Bavli Amudim (Routed vs. Consensus)')
ax1.set_title('(a) 14-Kernel Routing & Yield', loc='left', pad=7)
ax1.spines['top'].set_visible(False)
ax1.spines['right'].set_visible(False)
ax1.grid(axis='x', linestyle=':', alpha=0.5, color='#A0AEC0')
ax1.set_axisbelow(True)
ax1.legend(loc='lower right', frameon=True, facecolor='white', edgecolor='#E2E8F0', fontsize=6.6)

# Panel (b): Dialectical roles with clean non-overlapping x-labels & bar annotations
role_order = [
    ('memra', 'Memra', TEAL),
    ('mishnah', 'Mishnah', TEAL_LIGHT),
    ('terutz', 'Terutz', SAGE),
    ('beraita', 'Beraita', OCHRE),
    ('machloket', 'Machloket', TERRA),
    ('kushya', 'Kushya', PLUM),
]
r_labels = [x[1] for x in role_order]
r_vals = [data['roles'][x[0]] for x in role_order]
r_cols = [x[2] for x in role_order]
rx = np.arange(len(role_order))

bars = ax2.bar(rx, r_vals, width=0.58, color=r_cols, edgecolor='none')
for b, v in zip(bars, r_vals):
    ax2.text(b.get_x() + b.get_width()/2, v + 18, f'{v}\n{100*v/3184:.1f}%',
             ha='center', va='bottom', fontsize=6.2, color='#2D3748', linespacing=1.15)

ax2.set_xticks(rx)
ax2.set_xticklabels(r_labels, fontsize=6.6, rotation=28, ha='right', rotation_mode='anchor')
ax2.set_ylim(0, 1190)
ax2.set_ylabel('Compiled Layer 2 Theorems')
ax2.set_title('(b) Dialectical Roles (n = 3,184)', loc='left', pad=7)
ax2.spines['top'].set_visible(False)
ax2.spines['right'].set_visible(False)
ax2.grid(axis='y', linestyle=':', alpha=0.5, color='#A0AEC0')
ax2.set_axisbelow(True)

ax2.text(0.97, 0.94, '552 universal (∀) [17.3%]\n938 exact multi-read [29.5%]\n2,156 multi-clause [67.7%]',
         transform=ax2.transAxes, ha='right', va='top', fontsize=6.4,
         bbox=dict(boxstyle='round,pad=0.35', facecolor='#F7FAFC', edgecolor='#CBD5E0', lw=0.7),
         color='#2D3748')

plt.tight_layout(w_pad=2.0)
plt.savefig('/home/user/workspace/lean-talmud/paper/figures/fig_kernels_funnel.pdf', bbox_inches='tight')
plt.close()

# =========================================================================
# FIGURE 4: Whole-Shas Tractate Landscape (Top 16 by Theorems + Teiku vs Teyuvta)
# =========================================================================
bavli = [tr for tr in data['tractates'] if tr.get('hasBavli')]

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.0), gridspec_kw={'width_ratios': [1.22, 1.05]})

top_tr = sorted(bavli, key=lambda x: x['theorems'], reverse=True)[:16][::-1]
seder_colors = {
    'Zeraim': SAGE,
    'Moed': TEAL,
    'Nashim': PLUM,
    'Nezikin': TERRA,
    'Kodashim': OCHRE,
    'Tahorot': SLATE,
}
ty = np.arange(len(top_tr))
t_vals = [tr['theorems'] for tr in top_tr]
t_cols = [seder_colors[tr['seder']] for tr in top_tr]
ax1.barh(ty, t_vals, height=0.68, color=t_cols, alpha=0.92)
for i, tr in enumerate(top_tr):
    ax1.text(tr['theorems'] + 7, i, f"{tr['theorems']} ({tr['consensusAmudim']} am.)", va='center', fontsize=6.3, color='#2D3748')

ax1.set_yticks(ty)
ax1.set_yticklabels([tr['title'] for tr in top_tr], fontsize=7.0)
ax1.set_xlim(0, 495)
ax1.set_xlabel('Compiled Layer 2 Consensus Theorems')
ax1.set_title('(a) Top 16 Tractates by Theorems', loc='left', pad=7)
ax1.spines['top'].set_visible(False)
ax1.spines['right'].set_visible(False)
ax1.grid(axis='x', linestyle=':', alpha=0.5, color='#A0AEC0')
ax1.set_axisbelow(True)
patches = [mpatches.Patch(color=c, label=s) for s, c in seder_colors.items() if s != 'Tahorot']
ax1.legend(handles=patches, loc='lower right', fontsize=6.4, frameon=True, facecolor='white', edgecolor='#E2E8F0', ncol=2)

# Panel (b): Dialectical tension across all 37 tractates with zero overlapping labels
for tr in bavli:
    ax2.scatter(tr['teiku'], tr['teyuvta'],
                s=max(16, tr['amudim'] * 0.34),
                color=seder_colors[tr['seder']], alpha=0.82, edgecolors='white', linewidths=0.6)

annotations = {
    'Temurah': (1.4, 0.8),
    'Shabbat': (0.4, 2.6),
    'Bava Metzia': (-5.6, 3.0),
    'Yevamot': (-6.2, 2.2),
    'Bava Kamma': (0.0, 2.4),
    'Bava Batra': (-8.8, -1.6),
    'Chullin': (-5.8, -5.2),
    'Menachot': (-0.6, 3.6),
    'Nedarim': (1.8, 3.6),
}
for tr in bavli:
    if tr['title'] in annotations:
        dx, dy = annotations[tr['title']]
        tx, ty_pt = tr['teiku'], tr['teyuvta']
        ax2.annotate(tr['title'], (tx, ty_pt),
                     xytext=(tx + dx, ty_pt + dy),
                     fontsize=6.3, color='#1A202C',
                     arrowprops=dict(arrowstyle='-', color='#A0AEC0', lw=0.55, shrinkA=0, shrinkB=3))

ax2.set_xlim(-1.8, 33.0)
ax2.set_ylim(-1.8, 30.0)
ax2.set_xlabel('Unresolved Questions (Teiku, n = 318)')
ax2.set_ylabel('Formal Refutations (Teyuvta, n = 308)')
ax2.set_title('(b) Dialectical Tension (37 Tractates)', loc='left', pad=7)
ax2.spines['top'].set_visible(False)
ax2.spines['right'].set_visible(False)
ax2.grid(True, linestyle=':', alpha=0.5, color='#A0AEC0')
ax2.set_axisbelow(True)

plt.tight_layout(w_pad=2.4)
plt.savefig('/home/user/workspace/lean-talmud/paper/figures/fig_tractate_landscape.pdf', bbox_inches='tight')
plt.close()

# =========================================================================
# FIGURE 2: Stage 2 Calibration (Model Comparison) & Consensus Breakdown
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.40), gridspec_kw={'width_ratios': [1.30, 1.0]})

metrics = ['7-Way\nRouting', '1st-Pass\nLean OK', 'Post-Repair\nLean OK', 'Multi-Shitta\nContrast', 'Aggadah\nRejection']
gem_vals = [100.0, 40.0, 93.3, 12.0, 100.0]
son_vals = [100.0, 100.0, 100.0, 62.3, 100.0]
x = np.arange(len(metrics))
w = 0.36
gap = 0.03

b1 = ax1.bar(x - w/2 - gap/2, gem_vals, width=w, color=SLATE_LIGHT, edgecolor=SLATE, linewidth=0.6, label='gemini_3_flash (low)')
b2 = ax1.bar(x + w/2 + gap/2, son_vals, width=w, color=TEAL, edgecolor='none', label='claude_sonnet_5_5')
for b in b1:
    h = b.get_height()
    ax1.text(b.get_x() + b.get_width()/2 - 0.03, h + 2.4, f'{h:.0f}%', ha='center', va='bottom', fontsize=6.0, color='#2D3748')
for b in b2:
    h = b.get_height()
    ax1.text(b.get_x() + b.get_width()/2 + 0.03, h + 2.4, f'{h:.0f}%', ha='center', va='bottom', fontsize=6.0, color='#175C69', fontweight='bold')

ax1.set_xticks(x)
ax1.set_xticklabels(metrics, fontsize=6.8)
ax1.set_ylim(0, 118)
ax1.set_ylabel('Percentage (%)')
ax1.set_title('(a) Stage 2 Model Calibration (15 + 18 Readings)', loc='left', pad=7)
ax1.spines['top'].set_visible(False)
ax1.spines['right'].set_visible(False)
ax1.grid(axis='y', linestyle=':', alpha=0.5, color='#A0AEC0')
ax1.set_axisbelow(True)
ax1.legend(loc='lower right', fontsize=6.5, frameon=True, facecolor='white', edgecolor='#E2E8F0')

# Panel (b): Whole-Shas Three-Pass Consensus Partition (4,952 routed amudim)
cats = ['Unanimous\nApplicable\n(3/3)', 'Majority\nApplicable\n(2/3)', 'Majority\nRejected\n(1/3)', 'Unanimous\nRejected\n(0/3)']
vals = [904, 191, 236, 3621]
cols = [TEAL, TEAL_LIGHT, TERRA_LIGHT, SLATE_LIGHT]
cx = np.arange(len(cats))
cb = ax2.bar(cx, vals, width=0.56, color=cols, edgecolor='none')
for b, v in zip(cb, vals):
    ax2.text(b.get_x() + b.get_width()/2, v + 80, f'{v:,}\n({100*v/4952:.1f}%)', ha='center', va='bottom', fontsize=6.3, color='#2D3748')

ax2.set_xticks(cx)
ax2.set_xticklabels(cats, fontsize=6.6)
ax2.set_ylim(0, 4420)
ax2.set_ylabel('Routed Bavli Amudim')
ax2.set_title('(b) Three-Pass Consensus Filter (n = 4,952)', loc='left', pad=7)
ax2.spines['top'].set_visible(False)
ax2.spines['right'].set_visible(False)
ax2.grid(axis='y', linestyle=':', alpha=0.5, color='#A0AEC0')
ax2.set_axisbelow(True)

plt.tight_layout(w_pad=2.0)
plt.savefig('/home/user/workspace/lean-talmud/paper/figures/fig_calibration_checker.pdf', bbox_inches='tight')
plt.close()

print("Regenerated all 3 PDF figures cleanly.")
