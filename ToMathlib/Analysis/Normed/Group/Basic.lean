/-
Copyright (c) 2026 Oliver Butterley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Butterley, Yoh Tanimoto
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Norm of the extension by zero of a function on a subtype

## Main results

* `norm_extend_val_le`: if `‖g x‖ ≤ C` on a subtype, with `0 ≤ C`, then the extension of `g` by
  zero, `Function.extend Subtype.val g 0`, is bounded by `C` everywhere.
* `exists_norm_extend_val_le`: the extension by zero of a bounded function is bounded.
-/

@[expose] public section

open Function

variable {α E : Type*} [SeminormedAddGroup E] {p : α → Prop}

/-- The extension of a function `g` on a subtype by zero is bounded by any nonnegative bound
on `g`. -/
theorem norm_extend_val_le {g : Subtype p → E} {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C)
    (a : α) : ‖extend Subtype.val g 0 a‖ ≤ C := by
  by_cases ha : p a
  · rw [extend_val_apply ha]
    exact hC _
  · rwa [extend_val_apply' ha, Pi.zero_apply, norm_zero]

/-- The extension of a bounded function on a subtype by zero is bounded. -/
theorem exists_norm_extend_val_le {g : Subtype p → E} (hg : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    ∃ C, ∀ a, ‖extend Subtype.val g 0 a‖ ≤ C :=
  hg.elim fun C hC ↦
    ⟨max C 0, norm_extend_val_le (le_max_right C 0) fun x ↦ (hC x).trans (le_max_left C 0)⟩
