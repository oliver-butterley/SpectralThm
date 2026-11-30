/-
Copyright (c) 2026 Oliver Butterley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Butterley, Yoh Tanimoto
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Extending a measurable function from a measurable set

## Main results

* `MeasurableSet.measurable_extend_val`: extending a measurable function on a measurable set `s`
  by a measurable function outside `s` (`Function.extend Subtype.val g j`) is measurable.
-/

@[expose] public section

open Function

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {s : Set α}

/-- Extending a measurable function `g` on a measurable set `s` by a measurable function `j`
outside `s` gives a measurable function. -/
theorem MeasurableSet.measurable_extend_val (hs : MeasurableSet s) {g : s → β} {j : α → β}
    (hg : Measurable g) (hj : Measurable j) : Measurable (extend Subtype.val g j) :=
  (MeasurableEmbedding.subtypeVal hs).measurable_extend hg hj
