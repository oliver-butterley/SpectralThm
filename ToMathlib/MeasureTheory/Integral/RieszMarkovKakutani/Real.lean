/-
Copyright (c) 2025 Oliver Butterley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Butterley, Yoh Tanimoto
-/
module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Finiteness of the Riesz measure of a real positive functional

## Main results

* `RealRMK.isFiniteMeasure_rieszMeasure`: the Riesz measure of a positive linear functional `Λ` on
  `C_c(X, ℝ)` is finite if `Λ` is bounded on functions with values in `[0, 1]`.
-/

@[expose] public section

open scoped CompactlySupported

namespace RealRMK

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X]
  [BorelSpace X]

/-- The Riesz measure of a positive functional `Λ` is finite if `Λ` is bounded on functions with
values in `[0, 1]`. -/
theorem isFiniteMeasure_rieszMeasure (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ) {C : ℝ}
    (hΛ : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → Λ f ≤ C) :
    MeasureTheory.IsFiniteMeasure (rieszMeasure Λ) := by
  refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))⟩
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f, hf1, -, hfc, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  exact (rieszMeasure_le_of_eq_one Λ (f := ⟨f, hfc⟩) (fun x ↦ (hf01 x).1) hK
    fun x hx ↦ hf1 hx).trans (ENNReal.ofReal_le_ofReal (hΛ ⟨f, hfc⟩ hf01))

end RealRMK
