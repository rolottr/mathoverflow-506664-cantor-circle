/-
Copyright 2026 Nicolas Fernando Martini (proof)
Copyright 2026 The Formal Conjectures Authors (copied definitions `ternary`, `solutions`,
and statement of `mathoverflow_506664`; see NOTICE)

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
# Proof of MathOverflow 506664

The definitions `ternary` and `solutions` and the statement of `mathoverflow_506664` are
copied verbatim from `FormalConjectures/Mathoverflow/506664.lean` at commit
`2512c4587496855544953c73874432e58fa3ab6d` (Git blob `e1ba0c125e668c80820ab44e785e437a4f21a65d`).

We work inside a single depth-26 ternary square scaled by `N = 3^26`, track the scaled
circle deficit `x * d = N^2 - u^2 - v^2`, and certify via a 158-word finite return cover
that every cell in the invariant band `[lo, hi]` admits a strictly smaller descendant cell
in `[lo, hi]`. Because the depth-26 seed cell lies in `[lo, hi]` and every good cell yields
an element of `solutions`, the set `solutions` cannot have a least side length and is
therefore infinite.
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

namespace Internal

def N : ℚ := 2541865828329
def A : ℕ := 1704937136222
def C : ℕ := 1885277499668
def lo : ℕ := 2513703332896
def hi : ℕ := 4666725938884

/-- Coordinates and side length are scaled by N throughout the construction. -/
def Rep (u v d : ℚ) : Prop :=
  ∃ (k : ℕ) (da dc : ℕ → ℕ), 5 ≤ k ∧
    (∀ i < k, (da i = 0 ∨ da i = 2) ∧ (dc i = 0 ∨ dc i = 2)) ∧
    da 0 = 2 ∧ dc 0 = 2 ∧ da 1 = 0 ∧ dc 1 = 0 ∧ da 2 = 0 ∧ dc 2 = 2 ∧
    u = N * ternary k da ∧ v = N * ternary k dc ∧ d = N / 3 ^ k

def appendDigit (f : ℕ → ℕ) (k i n : ℕ) := if n = k then i else f n

lemma ternary_append (k i : ℕ) (f : ℕ → ℕ) :
    ternary (k+1) (appendDigit f k i) = ternary k f + (i : ℚ) / 3 ^ (k+1) := by
  unfold ternary
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp [appendDigit, (Finset.mem_range.mp hn).ne]
  · simp [appendDigit]

lemma extend {u v d : ℚ} (h : Rep u v d) (i j : ℕ)
    (hi' : i = 0 ∨ i = 2) (hj : j = 0 ∨ j = 2) :
    Rep (u + i*d/3) (v + j*d/3) (d/3) := by
  obtain ⟨k, f, g, hk, hf, h0, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩ := h
  refine ⟨k+1, appendDigit f k i, appendDigit g k j, by omega, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    by_cases he : n = k
    · simpa [appendDigit, he] using And.intro hi' hj
    · simpa [appendDigit, he] using hf n (by omega)
  · simpa [appendDigit, show 0 ≠ k by omega] using h0
  · simpa [appendDigit, show 0 ≠ k by omega] using h1
  · simpa [appendDigit, show 1 ≠ k by omega] using h2
  · simpa [appendDigit, show 1 ≠ k by omega] using h3
  · simpa [appendDigit, show 2 ≠ k by omega] using h4
  · simpa [appendDigit, show 2 ≠ k by omega] using h5
  · rw [ternary_append, pow_succ]; field_simp
  · rw [ternary_append, pow_succ]; field_simp
  · rw [pow_succ]; field_simp

/-- The box includes the far corner. The last equation defines the scaled deficit x. -/
structure Cell where
  u : ℚ
  v : ℚ
  d : ℚ
  x : ℚ
  rep : Rep u v d
  pos : 0 < d
  au : A ≤ u
  ua : u + d ≤ A + 1
  cv : C ≤ v
  vc : v + d ≤ C + 1
  eq : x * d = N^2 - u^2 - v^2

def Good (s : Cell) : Prop := lo ≤ s.x ∧ s.x ≤ hi

def digit (r n : ℕ) := r / 3^(25-n) % 3

set_option maxHeartbeats 2000000 in
lemma seed : ∃ s : Cell, Good s := by
  have rep : Rep A C 1 := by
    refine ⟨26, digit A, digit C, by decide, ?_, by decide, by decide, by decide,
      by decide, by decide, by decide, ?_, ?_, ?_⟩
    · intro i hi'
      interval_cases i <;> decide
    all_goals norm_num [ternary, Finset.sum_range_succ, digit, A, C, N]
  refine ⟨⟨A, C, 1, 3372974388733, rep, by norm_num, le_rfl, le_rfl, le_rfl, le_rfl,
    by norm_num [N, A, C]⟩, ?_⟩
  norm_num [Good, lo, hi]

inductive Move where
  | o | a | c | b

def Move.i : Move → ℕ
  | .a | .b => 2
  | _ => 0

def Move.j : Move → ℕ
  | .c | .b => 2
  | _ => 0

def shift (m : Move) := 2 * (m.i * A + m.j * C)

set_option maxHeartbeats 1500000 in
lemma child (s : Cell) (m : Move) :
    ∃ t : Cell, t.d < s.d ∧ 3*s.x - shift m - 8 ≤ t.x ∧ t.x ≤ 3*s.x - shift m := by
  let y : ℚ := 3*s.x - 2*(m.i*s.u + m.j*s.v) - ((m.i : ℚ)^2 + (m.j : ℚ)^2)*s.d/3
  have h := extend s.rep m.i m.j (by cases m <;> decide) (by cases m <;> decide)
  have he : y * (s.d/3) =
      N^2 - (s.u + m.i*s.d/3)^2 - (s.v + m.j*s.d/3)^2 := by
    unfold y
    linear_combination s.eq
  refine ⟨⟨_, _, _, y, h, by linarith [s.pos], ?_, ?_, ?_, ?_, he⟩, ?_, ?_, ?_⟩
  all_goals
    cases m <;> simp only [y, shift, Move.i, Move.j, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_zero] <;> linarith only [s.pos, s.au, s.ua, s.cv, s.vc]

/- The preimage of a band is rounded inwards to integer endpoints. For the left
endpoint we also reserve eight units for the error in the next score. -/
def left : List Move → ℕ
  | [] => lo
  | m :: w => (left w + shift m + 10) / 3

def right : List Move → ℕ
  | [] => hi
  | m :: w => (right w + shift m) / 3

lemma followWord (w : List Move) (s : Cell) (hl : left w ≤ s.x) (hr : s.x ≤ right w) :
    ∃ t : Cell, Good t ∧ t.d ≤ s.d ∧ (w ≠ [] → t.d < s.d) := by
  induction w generalizing s with
  | nil => exact ⟨s, ⟨hl, hr⟩, le_rfl, by simp⟩
  | cons m w ih =>
    obtain ⟨t, hlt, h1, h2⟩ := child s m
    have l : left w + shift m + 8 ≤ 3 * left (m :: w) := by rw [left]; omega
    have r : 3 * right (m :: w) ≤ right w + shift m := by rw [right]; omega
    have l' : (left w : ℚ) + shift m + 8 ≤ 3 * left (m :: w) := by exact_mod_cast l
    have r' : 3 * (right (m :: w) : ℚ) ≤ right w + (shift m : ℚ) := by exact_mod_cast r
    obtain ⟨u, hg, hu, _⟩ := ih t (by linarith only [hl, h1, l']) (by linarith only [hr, h2, r'])
    exact ⟨u, hg, hu.trans hlt.le, fun _ => hu.trans_lt hlt⟩

/-- Each next interval starts weakly before the previous endpoint. -/
def chain (p : ℕ) : List (List Move) → Bool
  | [] => decide (hi ≤ p)
  | [] :: _ => false
  | (m :: w) :: ws => decide (left (m :: w) ≤ p) && chain (right (m :: w)) ws

lemma chain_sound (ws : List (List Move)) (p : ℕ) (h : chain p ws = true)
    (x : ℚ) (hp : p < x) (hx : x ≤ hi) :
    ∃ w : List Move, w ≠ [] ∧ left w ≤ x ∧ x ≤ right w := by
  induction ws generalizing p with
  | nil =>
    have h' : hi ≤ p := of_decide_eq_true h
    exact False.elim (hp.not_ge (hx.trans (by exact_mod_cast h')))
  | cons w ws ih =>
    cases w with
    | nil => simp [chain] at h
    | cons m w =>
      rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases le_or_gt x (right (m :: w) : ℚ) with hr | hr
      · exact ⟨m :: w, by simp, le_trans (by exact_mod_cast h.1) hp.le, hr⟩
      · exact ih _ h.2 hr

open Move in
def words : List (List Move) :=
  [[a,o,o,b,b,o], [c,o,o,o,o,o,o,b,o], [a,o,o,b,b,o,c,b,b,a,o,o],
   [c,o,o,o,o,o,o,b,o,c,b,b], [a,o,o,b,b,o,c,b,b], [c,o,o,o,o,o,o,b,a,o,o,o],
   [a,o,o,b,b,o,b,o,o,o,o,b,b], [c,o,o,o,o,o,o,b,o,b,b,b,o,b,b], [a,o,o,b,b,o,b,o,o,o,a,o,o,o],
   [c,o,o,o,o,o,o,b,o,b,b,b], [a,o,o,b,b,o,b,o,o,o], [c,o,o,o,o,o,o,b],
   [a,o,o,b,b,o,b,o], [c,o,o,o,o,o,o,b,b,b], [a,o,o,b,b,o,b,o,b,o,o,o],
   [c,o,o,o,o,o,o,b,b,b,c,b,b,b], [a,o,o,b,b,o,b,o,b,o,o,o,b,o,o], [c,o,o,o,o,o,o,b,b,b,b,o,o],
   [a,o,o,b,b,o,b,o,c,b,b,b], [c,o,o,o,o,o,a,o,o], [a,o,o,b,b,o,b,o,b,a,o,o],
   [c,o,o,o,o,o,a,o,o,c,b,b], [a,o,o,b,b,o,b,o,b], [c,o,o,o,o,o],
   [a,o,o,b,b], [c,o,o,o,o], [a,o,o,b,b,b],
   [a,o,a,o,o,a,o,o], [a,o,o,b,b,b,c,b,b], [c,o,o,o,o,b,o,b,a,o,o,o],
   [a,o,a,o,o,a,o,o,b,o,o,b,o], [a,o,o,b,b,b,b,o,o,o,a,o,o,o], [c,o,o,o,o,b,o,b,o,b,b,b],
   [a,o,o,b,b,b,b,o,o,o], [c,o,o,o,o,b,o,b], [a,o,a,o,o],
   [c,o,o,o], [a,o], [c,o,a,o,o,b],
   [c,o,a,o,o,b,c,b,b,o,o,b], [a,o,c,b,b,o,a,o,o,b,b,o,o,b,o], [c,o,a,o,o,b,c,b,b,o,o,b,c,b,b],
   [a,o,c,b,b,o,a,o,o,b,b,o,o,b,o,b,b], [c,o,a,o,o,b,c,b,b,o,o,b,b,o,o,o], [a,o,c,b,b,o,a,o,o,b,b,o,o,b,a,o,o,b],
   [c,o,a,o,o,b,c,b,b,o,o,b,b,o,o,o,c,b,b,o], [c,o,a,o,o,b,c,b,b,o,o,b,c,b,b,b,o,b,b,o,o], [a,o,c,b,b,o,a,o,o,b,b,o,o,b,a,o,o,b,c,b,b],
   [c,o,a,o,o,b,c,b,b,o,o,b,b,o,o,o,c,b,b,o,b], [c,o,a,o,o,b,c,b,b,o,o,b,c,b,b,b,o,b,b,o], [c,o,a,o,o,b,c,b,b,o,o,b,b,o,o,o,c,b,b],
   [a,o,c,b,b,o,a,o,o,b,b,o,o,b], [c,o,a,o,o,b,c,b,b,o,o,b,b,o], [a,o,c,b,b,o,a,o,o,b,b,o,o,b,b,b,a,o,o],
   [a,o,c,b,b,o,a,o,o,b,b,o,a,o,o,o,b,o,o,b], [a,o,c,b,b,o,a,o,o,b,b,o,o,b,b,b,a,o,o,b,o], [c,o,a,o,o,b,c,b,b,o,o,b,b,o,c,b,b,o,a,o,o],
   [a,o,c,b,b,o,a,o,o,b,b,o,a,o,o,o,b,o,o,b,b], [a,o,c,b,b,o,a,o,o,b,b,o,o,b,b,b,a,o,o,b], [c,o,a,o,o,b,c,b,b,o,o,b,b,o,c,b,b,o],
   [a,o,c,b,b,o,a,o,o,b,b,o,o,b,b,b], [c,o,a,o,o,b,c,b,b,o,o,b,b,o,b,o,o], [a,o,c,b,b,o,a,o,o,b,b,o,a,o,o],
   [c,o,a,o,o,b,c,b,b,o,o,b,b,o,b], [a,o,c,b,b,o,a,o,o,b,b,o], [a,o,c,b,b,o],
   [c,o], [a,o,b,b], [c,o,c,b,b],
   [a,a,o,o,o], [c,o,b,o,o,o], [a,o,b,b,b],
   [c,o,b,o,o], [a,a,o,o], [c,o,b,o],
   [a,a,o,o,b], [c,o,b,o,b,o], [a,a,o,o,b,b,o],
   [a], [c], [c,c,b,b,o,o,b],
   [a,b,o,b,o,b], [c,c,b,b,o], [a,b,o,b],
   [c,c,b,b], [a,b,o,b,b], [c,b,o,o,o],
   [a,b,o,b,b,b], [c,c,b,b,b], [a,b,a,o,o],
   [c,b,o,o], [a,b], [c,b,a,o,o,b],
   [c,b,a,o,o,b,c,b,b,o,o,b], [a,b,c,b,b,o,a,o,o,b,b,o,o,b,o], [c,b,a,o,o,b,c,b,b,o,o,b,c,b,b],
   [a,b,c,b,b,o,a,o,o,b,b,o,o,b,o,b,b], [c,b,a,o,o,b,c,b,b,o,o,b,b,o,o,o], [a,b,c,b,b,o,a,o,o,b,b,o,o,b,a,o,o,b],
   [c,b,a,o,o,b,c,b,b,o,o,b,b,o,o,o,c,b,b,o], [c,b,a,o,o,b,c,b,b,o,o,b,c,b,b,b,o,b,b,o,o], [a,b,c,b,b,o,a,o,o,b,b,o,o,b,a,o,o,b,c,b,b],
   [c,b,a,o,o,b,c,b,b,o,o,b,b,o,o,o,c,b,b,o,b], [c,b,a,o,o,b,c,b,b,o,o,b,c,b,b,b,o,b,b,o], [c,b,a,o,o,b,c,b,b,o,o,b,b,o,o,o,c,b,b],
   [a,b,c,b,b,o,a,o,o,b,b,o,o,b], [c,b,a,o,o,b,c,b,b,o,o,b,b,o], [a,b,c,b,b,o,a,o,o,b,b,o,o,b,b,b,a,o,o],
   [a,b,c,b,b,o,a,o,o,b,b,o,a,o,o,o,b,o,o,b], [a,b,c,b,b,o,a,o,o,b,b,o,o,b,b,b,a,o,o,b,o], [c,b,a,o,o,b,c,b,b,o,o,b,b,o,c,b,b,o,a,o,o],
   [a,b,c,b,b,o,a,o,o,b,b,o,a,o,o,o,b,o,o,b,b], [a,b,c,b,b,o,a,o,o,b,b,o,o,b,b,b,a,o,o,b], [c,b,a,o,o,b,c,b,b,o,o,b,b,o,c,b,b,o],
   [a,b,c,b,b,o,a,o,o,b,b,o,o,b,b,b], [c,b,a,o,o,b,c,b,b,o,o,b,b,o,b,o,o], [a,b,c,b,b,o,a,o,o,b,b,o,a,o,o],
   [c,b,a,o,o,b,c,b,b,o,o,b,b,o,b], [a,b,c,b,b,o,a,o,o,b,b,o], [a,b,c,b,b,o],
   [c,b], [a,b,b,b], [c,b,c,b,b],
   [a,b,b,b,b,o,b,o], [c,b,b,o,o,o,o,b,b,b], [a,b,b,b,b,o,b,o,b,o,o,o],
   [c,b,b,o,o,o,o,b,b,b,c,b,b,b], [c,b,c,b,b,c,b,b,o,b,b,o,b], [a,b,b,b,b,o,b,o,c,b,b,b],
   [c,b,b,o,o,o,a,o,o], [c,b,c,b,b,c,b,b], [c,b,b,o,o,o],
   [a,b,b,b,b], [c,b,b,o,o], [a,b,b,b,b,b],
   [c,b,b,o,o,b,o,b,o], [a,b,b,b,b,b,c,b,b,a,o,o], [c,b,b,o,o,b,o,b,o,c,b,b],
   [a,b,b,b,b,b,c,b,b], [c,b,b,o,o,b,o,b,a,o,o,o], [a,b,b,b,b,b,b,o,o,o,o,b,b],
   [c,b,b,o,o,b,o,b,o,b,b,b,o,b,b], [a,b,b,b,b,b,b,o,o,o,a,o,o,o], [c,b,b,o,o,b,o,b,o,b,b,b],
   [a,b,b,b,b,b,b,o,o,o], [c,b,b,o,o,b,o,b], [a,b,b,b,b,b,b,o],
   [c,b,b,o,o,b,o,b,b,b], [a,b,b,b,b,b,b,o,b,o,o,o], [c,b,b,o,o,b,o,b,b,b,c,b,b,b],
   [a,b,b,b,b,b,b,o,b,o,o,o,b,o,o], [c,b,b,o,o,b,o,b,b,b,b,o,o], [a,b,b,b,b,b,b,o,c,b,b,b],
   [c,b,b,o,o,b,a,o,o], [a,b,b,b,b,b,b,o,b,a,o,o], [c,b,b,o,o,b,a,o,o,c,b,b],
   [a,b,b,b,b,b,b,o,b], [c,b,b,o,o,b]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover : chain (lo - 1) words = true := by decide +kernel

theorem smaller (s : Cell) (h : Good s) : ∃ t : Cell, Good t ∧ t.d < s.d := by
  have hp : ((lo - 1 : ℕ) : ℚ) < lo := by norm_num [lo]
  obtain ⟨w, hn, hl, hr⟩ := chain_sound words _ cover s.x (hp.trans_le h.1) h.2
  obtain ⟨t, ht, _, hs⟩ := followWord w s hl hr
  exact ⟨t, ht, hs hn⟩

def triple (s : Cell) : ℚ × ℚ × ℚ := (s.u/N, s.v/N, s.d/N)

set_option maxHeartbeats 1000000 in
lemma solution (s : Cell) (h : Good s) : triple s ∈ solutions := by
  obtain ⟨k, f, g, hk, hfg, h0, h1, h2, h3, h4, h5, hu, hv, hd⟩ := s.rep
  have hn : 0 < N := by norm_num [N]
  have au := s.au
  have ua := s.ua
  have cv := s.cv
  have vc := s.vc
  obtain ⟨xl, xh⟩ := h
  norm_num [A, C, lo, hi] at au ua cv vc xl xh
  have hp := s.pos
  have lowerV := mul_pos (show 0 < 9*s.x - 12*s.v - 4*s.d by linarith) hp
  have lowerU := mul_pos (show 0 < 9*s.x - 12*s.u - 4*s.d by linarith) hp
  have upperV := mul_pos (show 0 < 6*s.u + 18*s.v + 10*s.d - 9*s.x by linarith) hp
  have upperU := mul_pos (show 0 < 18*s.u + 6*s.v + 10*s.d - 9*s.x by linarith) hp
  refine ⟨k, f, g, hk, hfg, h0, h1, h2, h3, h4, h5, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [triple]
  · rw [hu, mul_div_cancel_left₀ _ hn.ne']
  · rw [hv, mul_div_cancel_left₀ _ hn.ne']
  · rw [hd]; field_simp
  · rw [le_div_iff₀ hn]; unfold N; linarith
  · rw [div_le_iff₀ hn]; unfold N; linarith
  · rw [le_div_iff₀ hn]; unfold N; linarith
  · rw [div_le_iff₀ hn]; unfold N; linarith
  all_goals
    field_simp
    linarith only [s.eq, lowerV, upperV, lowerU, upperU]

end Internal

/-- Backing theorem: there are infinitely many rational triples `(a, c, L)` satisfying the
ternary expansion and circle-crossing inequalities of MathOverflow 506664. -/
theorem mathoverflow_506664_thm : solutions.Infinite := by
  intro hf
  let S := Internal.triple '' {s : Internal.Cell | Internal.Good s}
  have sub : S ⊆ solutions := by
    rintro _ ⟨s, hs, rfl⟩
    exact Internal.solution s hs
  obtain ⟨s, hs⟩ := Internal.seed
  have ne : S.Nonempty := ⟨Internal.triple s, s, hs, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hmin⟩ :=
    Set.exists_min_image S (fun z => z.2.2) (hf.subset sub) ne
  obtain ⟨v, hv, hlt⟩ := Internal.smaller u hu
  exact (not_le_of_gt (div_lt_div_of_pos_right hlt (show 0 < Internal.N by norm_num [Internal.N])))
    (hmin (Internal.triple v) ⟨v, hv, rfl⟩)

end Mathoverflow506664

end
