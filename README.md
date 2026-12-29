# MathOverflow 506664: Infinitely Many Cantor-Type Ternary Rational Squares Crossing the Unit Circle

A complete, self-contained **Lean 4** (`v4.37.0`, Mathlib `v4.37.0`, module system) proof settling [MathOverflow question 506664](https://mathoverflow.net/questions/506664) affirmatively and proving `Mathoverflow506664.mathoverflow_506664 : solutions.Infinite` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjectures/Mathoverflow/506664.lean).

**Status:** Preliminary release `v0.1.0` — machine-checked by the Lean 4.37.0 kernel (`leanchecker`), out-of-band axiom audit (`propext`, `Classical.choice`, `Quot.sound` only), `lake comparator`, and independent second kernels (`con-ron` and `nanoda`), with two independent cross-family AI blind reviews (`no objection`); **not yet human peer-reviewed**.

## Evidence summary

| Axis | Status |
|---|---|
| **Formal verification** | Lean 4 `v4.37.0` (`MO506664.lean`, `Solution.lean`): zero `sorry`, `admit`, `native_decide`, or custom axioms; replayed by `leanchecker`, `lake comparator`, `con-ron`, and `nanoda` |
| **Statement fidelity** | `def ternary`, `def solutions`, and `theorem mathoverflow_506664` copied verbatim from `FormalConjectures/Mathoverflow/506664.lean` at commit `2512c4587496855544953c73874432e58fa3ab6d` (Git blob `e1ba0c125e668c80820ab44e785e437a4f21a65d`, SHA-256 `3b0c7086d0be253c813ac2a985b903e4d14b07813a2ab4d3754f00eaae93efd1`), checked by `scripts/verify_statements.py` and `lake comparator` |
| **Mathematical review** | Two independent cross-family AI blind reviews (`no objection` on the pre-port `v4.34.1` proof and exact arithmetic); no human peer review |

## Theorem

### In words

There exist infinitely many rational triples $(a, c, L)$ such that for some integer $k \ge 5$ and base-$3$ digit sequences $a_1, \dots, a_k, c_1, \dots, c_k \in \{0, 2\}$ with $a_1 = c_1 = 2$, $a_2 = c_2 = 0$, $a_3 = 0$, and $c_3 = 2$:

- $a = \sum_{i=1}^k a_i 3^{-i} \in [18/27, 19/27]$, $c = \sum_{i=1}^k c_i 3^{-i} \in [20/27, 21/27]$, and $L = 3^{-k}$;
- $a^2 + \bigl(c + \tfrac{2L}{3}\bigr)^2 < 1 < \bigl(a + \tfrac{L}{3}\bigr)^2 + (c + L)^2$;
- $\bigl(a + \tfrac{2L}{3}\bigr)^2 + c^2 < 1 < \bigl(c + \tfrac{L}{3}\bigr)^2 + (a + L)^2$.

### In Lean (`Challenge.lean` / `Solution.lean`)

```lean
namespace Mathoverflow506664

def ternary (k : ℕ) (d : ℕ → ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (d i : ℚ) / 3 ^ (i + 1)

def solutions : Set (ℚ × ℚ × ℚ) :=
  {t | ∃ (k : ℕ) (da dc : ℕ → ℕ), 5 ≤ k ∧
    (∀ i < k, (da i = 0 ∨ da i = 2) ∧ (dc i = 0 ∨ dc i = 2)) ∧
    da 0 = 2 ∧ dc 0 = 2 ∧ da 1 = 0 ∧ dc 1 = 0 ∧ da 2 = 0 ∧ dc 2 = 2 ∧
    t.1 = ternary k da ∧ t.2.1 = ternary k dc ∧ t.2.2 = (1 : ℚ) / 3 ^ k ∧
    t.1 ∈ Set.Icc (18 / 27 : ℚ) (19 / 27) ∧
    t.2.1 ∈ Set.Icc (20 / 27 : ℚ) (21 / 27) ∧
    t.1 ^ 2 + (t.2.1 + 2 * t.2.2 / 3) ^ 2 < 1 ∧
    1 < (t.1 + t.2.2 / 3) ^ 2 + (t.2.1 + t.2.2) ^ 2 ∧
    (t.1 + 2 * t.2.2 / 3) ^ 2 + t.2.1 ^ 2 < 1 ∧
    1 < (t.2.1 + t.2.2 / 3) ^ 2 + (t.1 + t.2.2) ^ 2}

theorem mathoverflow_506664 : solutions.Infinite
```

## What is not claimed

- The proof establishes `Mathoverflow506664.mathoverflow_506664 : solutions.Infinite` unconditionally. It does **not** formalize in Lean the separate geometric consequence mentioned in the upstream docstring (that the unit circle contains uncountably many transcendental points in the middle-third Cantor set).
- No novelty is claimed beyond the prior-work sources checked on 29 December 2026 (listed below).

## Proof overview

Fix the depth-$26$ scaling denominator $N = 3^{26} = 2{,}541{,}865{,}828{,}329$ and a single depth-$26$ seed cell with lower corner $(A, C) = (1{,}704{,}937{,}136{,}222,\; 1{,}885{,}277{,}499{,}668)$ and scaled side length $d = 1$. Inside the box $[A, A+1] \times [C, C+1]$ (requiring $u + d \le A + 1$ and $v + d \le C + 1$), define the scaled circle deficit $x \in \mathbb{Q}$ of a ternary sub-square $(u, v, d)$ by

$$x \cdot d = N^2 - u^2 - v^2.$$

1. **Exact transition and uniform drift bound (`child`):** Appending a digit pair $(i, j) \in \{0, 2\}^2$ maps $(u, v, d) \mapsto (u + id/3,\; v + jd/3,\; d/3)$ and updates the scaled deficit exactly to
   $$x' = 3x - 2(iu + jv) - \frac{i^2 + j^2}{3}\, d.$$
   Because $A \le u \le u + d \le A + 1$ and $C \le v \le v + d \le C + 1$, the drift relative to $3x - \mathrm{shift}(i, j)$ (where $\mathrm{shift}(i, j) = 2(iA + jC)$) always lies in $[-8, 0]$ for every descendant cell at arbitrary depth.
2. **Sufficient invariant band (`solution`):** Setting $\mathrm{lo} = 2{,}513{,}703{,}332{,}896$ and $\mathrm{hi} = 4{,}666{,}725{,}938{,}884$, every cell $(u, v, d)$ in the box with $x \in [\mathrm{lo}, \mathrm{hi}]$ satisfies all four strict circle-crossing inequalities and both interval constraints, so $(u/N, v/N, d/N) \in \mathrm{solutions}$.
3. **Seed (`seed`):** The depth-$26$ cell $(A, C, 1)$ has valid $\{0, 2\}$ base-$3$ expansions starting with $200$ and $202$, and its scaled deficit $x = N^2 - A^2 - C^2 = 3{,}372{,}974{,}388{,}733$ lies strictly inside $[\mathrm{lo}, \mathrm{hi}]$.
4. **Finite return cover (`words`, `cover`, `chain_sound`, `followWord`, `smaller`):** Pulling $[\mathrm{lo}, \mathrm{hi}]$ back step by step along a nonempty word $w \in \{o, a, c, b\}^+$ with conservative inward integer rounding (`left (m :: w) = (left w + shift m + 10) / 3`, `right (m :: w) = (right w + shift m) / 3`) yields an integer interval $[\mathrm{left}(w), \mathrm{right}(w)]$ from which following $w$ is guaranteed to land back in $[\mathrm{lo}, \mathrm{hi}]$ with strictly smaller side length. An explicit list `words` of $158$ nonempty words (lengths $1$ to $21$) forms a connected overlapping cover of $(\mathrm{lo} - 1, \mathrm{hi}]$, verified inside Lean by kernel reduction (`decide +kernel`).
5. **Infinitude (`mathoverflow_506664`):** The image $S \subseteq \mathrm{solutions}$ of all good cells is nonempty (by `seed`) and has no element of minimum side length $d/N$ (by `smaller`). Hence $S$ cannot be finite, so `solutions.Infinite`.

## Prior work

Checked on **29 December 2026**:

- [MathOverflow question 506664](https://mathoverflow.net/questions/506664) (*"Rational solutions to some inequalities"*, asked by `user109015`): **0 answers**, unanswered.
- [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures): `FormalConjectures/Mathoverflow/506664.lean` at `main` (commit `2512c4587496855544953c73874432e58fa3ab6d`, blob `e1ba0c125e668c80820ab44e785e437a4f21a65d`) remains `research open` with `sorry`; 0 open pull requests referencing `506664`.
- `BoltonBailey/formal-conjectures-ai-review`: 0 PRs or files referencing `506664`.
- `lefttosolve2/open-math-agents`: 0 files or issues referencing `506664`.
- GitHub code search (`mathoverflow_506664`): only `google-deepmind/formal-conjectures`.
- [Palomar Registry](https://palomar-registry.org/): 0 entries referencing `506664` or `Mathoverflow506664`.

No earlier proof or formalization of `Mathoverflow506664.mathoverflow_506664` was found on 29 December 2026 in these sources.

## Repository layout

- `Challenge.lean` — High-trust challenge statement importing `Mathlib` only, with verbatim `ternary`, `solutions`, and `mathoverflow_506664 := by sorry`.
- `MO506664.lean` — Self-contained proof module containing the depth-26 seed, transition lemma, 158-word cover, and backing theorem `mathoverflow_506664_thm`.
- `Solution.lean` — Public solution module declaring `Mathoverflow506664.mathoverflow_506664 := mathoverflow_506664_thm`.
- `comparator.json` — Registry comparator configuration pairing `Challenge` and `Solution` on `Mathoverflow506664.mathoverflow_506664` with axioms `propext`, `Quot.sound`, `Classical.choice`.
- `upstream/506664.lean.txt` — Verbatim copy of the pinned upstream `FormalConjectures/Mathoverflow/506664.lean` (not imported/compiled).
- `scripts/verify_statements.py`, `scripts/lean_gate.py`, `scripts/lean/GateAudit.lean`, `scripts/second_kernel.sh` — Verification and audit scripts.
- `formalization.yaml`, `CITATION.cff`, `NOTICE`, `LICENSE` — Registry metadata and Apache-2.0 license.

## How to verify

Requires [elan](https://lean-lang.org/install/) (`lean-toolchain` pins `leanprover/lean4:v4.37.0`) and Python 3:

```sh
bash verify.sh
```

`verify.sh` checks statement/definition identity against `upstream/506664.lean.txt`, fetches the Mathlib `v4.37.0` build cache if needed, builds `MO506664`, `Challenge`, and `Solution` with zero unexpected warnings, verifies `Challenge.lean` elaborates with exactly one `sorry`, runs `scripts/lean_gate.py` (source scan, pinned packages, `leanchecker` kernel replay, out-of-band axiom audit), runs `lake comparator --config comparator.json`, and prints `VERIFY_OK`.

To run independent second-kernel verification (`con-ron` and `nanoda`, bundled in Lean `v4.37.0`):

```sh
bash scripts/second_kernel.sh
```

## AI involvement

- **Proof discovery & initial Lean formalization:** OpenAI Codex GPT-6.3 Astra (under author direction) discovered the depth-26 scaled deficit invariant and 158-word finite return cover and wrote the initial Lean 4 (`v4.34.1`) proof.
- **Independent blind reviews:** Two cross-family blind reviews audited the pre-port `v4.34.1` proof, back-translated the formal statement against MathOverflow 506664 and upstream blob `e1ba0c125e668c80820ab44e785e437a4f21a65d`, and checked the arithmetic independently: Google Gemini 4 Neon (`no objection`, plus independent Lean kernel replay) and Anthropic Claude Opus 5.5 (`no objection`, with six cosmetic/packaging notes addressed in this release).
- **Port & packaging:** Google Gemini 4 Neon ported the proof to Lean/Mathlib `v4.37.0` and the module system (`module` headers, `@[expose] public section`, `Challenge`/`Solution` split, `namespace Internal` for helpers, updated headers/docstrings, anchored statement check) without modifying any definition, theorem statement, numerical constant, word list, or proof tactic.
- **Human supervision:** Nicolas Fernando Martini directed the project, reviewed the release scope, and approved publication. No independent human mathematician has peer-reviewed the proof; mathematical soundness rests on the Lean 4.37.0 kernel, `leanchecker`, `lake comparator`, `con-ron`, and `nanoda`.

## License

Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
