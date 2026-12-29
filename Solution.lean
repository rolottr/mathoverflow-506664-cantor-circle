/-
Copyright 2026 Nicolas Fernando Martini (proof)
Copyright 2026 The Formal Conjectures Authors (copied statement; see NOTICE)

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
public import MO506664

/-!
# Solution Module: MathOverflow 506664

Public entry point compared against `Challenge.lean` by `comparator.json`.
Declares `Mathoverflow506664.mathoverflow_506664 : solutions.Infinite` directly from
`MO506664.lean` with no `sorry`, `admit`, or `native_decide`, depending only on the
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
-/

@[expose] public section

namespace Mathoverflow506664

/-- There are infinitely many rational triples `(a, c, L)` satisfying the ternary expansion
and circle-crossing inequalities of MathOverflow 506664. -/
theorem mathoverflow_506664 : solutions.Infinite :=
  mathoverflow_506664_thm

end Mathoverflow506664

end
