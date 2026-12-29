/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge Statement: MathOverflow 506664

Verbatim statement of `Mathoverflow506664.mathoverflow_506664` and its two definitions
(`ternary` and `solutions`) from `google-deepmind/formal-conjectures`,
`FormalConjectures/Mathoverflow/506664.lean` at commit
`2512c4587496855544953c73874432e58fa3ab6d` (Git blob `e1ba0c125e668c80820ab44e785e437a4f21a65d`).
This file imports `Mathlib` only and contains no proofs; the single `sorry` is the
compared theorem target proved in `Solution.lean`.
-/

@[expose] public section

namespace Mathoverflow506664

/-- The rational number $\sum_{i=1}^k d_i/3^i$, with $d_i$ stored at index $i-1$. -/
def ternary (k : ℕ) (d : ℕ → ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (d i : ℚ) / 3 ^ (i + 1)

/-- The triples $(a,c,L)$ satisfying the ternary expansion conditions and both pairs of
strict inequalities. -/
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

/-- There are infinitely many rational triples `(a, c, L)` satisfying the ternary expansion
and circle-crossing inequalities of MathOverflow 506664. -/
theorem mathoverflow_506664 : solutions.Infinite := by
  sorry

end Mathoverflow506664

end
