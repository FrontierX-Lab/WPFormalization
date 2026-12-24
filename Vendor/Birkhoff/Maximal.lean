/-
Copyright (c) 2025 Lua Viana Reis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lua Viana Reis

Adapted from https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/BirkhoffSum/Maximal.lean.
Keeps only the integral form needed by the pointwise proof.
-/
module

public import WPFormalization.Probability.BirkhoffVendor.Integrable

import Mathlib.Algebra.Order.Group.PartialSups
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The integral form of the maximal ergodic inequality for real observables. -/

@[expose] public section

namespace WP.Probability.BirkhoffVendor

open MeasureTheory Measure MeasurableSpace Filter Topology

variable {α M : Type*} {f : α → α} {g : α → M} {m n : ℕ} {x : α}

section BirkhoffMax

/-- The maximum of the Birkhoff sums of `g` along orbits of `f` from `0` to `n`. -/
def birkhoffMax [AddCommMonoid M] [SemilatticeSup M]
    (f : α → α) (g : α → M) : ℕ →o (α → M) :=
  partialSups (birkhoffSum f g)

lemma birkhoffMax_monotone [AddCommMonoid M] [SemilatticeSup M] : Monotone (birkhoffMax f g) :=
  (birkhoffMax ..).mono

@[gcongr]
lemma birkhoffMax_apply_mono [AddCommMonoid M] [SemilatticeSup M] (h : m ≤ n) :
    birkhoffMax f g m x ≤ birkhoffMax f g n x :=
  (birkhoffMax ..).mono h _

lemma birkhoffMax_nonneg [AddCommMonoid M] [SemilatticeSup M] : 0 ≤ birkhoffMax f g n x :=
  (birkhoffMax ..).mono n.zero_le x

variable [AddCommGroup M]

variable [SemilatticeSup M] [IsOrderedAddMonoid M] in
lemma birkhoffMax_succ :
    birkhoffMax f g (n + 1) x = 0 ⊔ (g x + birkhoffMax f g n (f x)) := by
  have : birkhoffSum f g ∘ (· + 1) = (g + birkhoffSum f g · ∘ f) :=
    funext <| fun k ↦ birkhoffSum_succ' ..
  rw [birkhoffMax, partialSups_add_one', this, partialSups_const_add]
  simp [Pi.partialSups_apply]

variable [LinearOrder M] [IsOrderedAddMonoid M]

lemma birkhoffMax_succ' (hpos : 0 < birkhoffMax f g (n + 1) x) :
    birkhoffMax f g (n + 1) x = g x + birkhoffMax f g n (f x) := by
  rw [birkhoffMax_succ, birkhoffMax, lt_sup_iff] at hpos
  rcases hpos with h | h
  · grind
  · rw [birkhoffMax_succ, birkhoffMax, sup_of_le_right h.le]

lemma birkhoffMax_le_self_add_comp (hpos : 0 < birkhoffMax f g n x) :
    birkhoffMax f g n x ≤ g x + birkhoffMax f g n (f x) := by
  have hle : birkhoffMax f g n x ≤ birkhoffMax f g (n + 1) x := birkhoffMax_apply_mono n.le_succ
  rwa [birkhoffMax_succ' (hpos.trans_le hle)] at hle

lemma birkhoffMax_le_indicator_add_comp :
    birkhoffMax f g n x ≤ (birkhoffMax f g n).support.indicator g x + birkhoffMax f g n (f x) := by
  by_cases hx : x ∈ (birkhoffMax f g n).support
  · simpa [hx] using birkhoffMax_le_self_add_comp (birkhoffMax_nonneg.lt_of_ne' hx)
  · simp [hx, Function.notMem_support.mp hx, birkhoffMax_nonneg]

end BirkhoffMax

variable {g : α → ℝ}

@[fun_prop]
lemma measurable_birkhoffMax {mα : MeasurableSpace α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (birkhoffMax f g n) := by
  unfold birkhoffMax
  induction n <;> measurability

section MeasurePreserving

attribute [local fun_prop] MeasurePreserving.integrable_comp_of_integrable

variable {mα : MeasurableSpace α} (μ : Measure α)

@[fun_prop]
lemma aestronglyMeasurable_birkhoffMax
    (hf : QuasiMeasurePreserving f μ μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (birkhoffMax f g n) μ := by
  unfold birkhoffMax
  induction n <;> measurability

@[fun_prop]
lemma integrable_birkhoffMax (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    Integrable (birkhoffMax f g n) μ := by
  unfold birkhoffMax
  induction n with
  | zero => simp
  | succ n hn => simpa using hn.sup (by fun_prop)

lemma setIntegral_support_birkhoffMax_nonneg (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    0 ≤ ∫ x in (birkhoffMax f g n).support, g x ∂μ := by
  have hg₁ : AEStronglyMeasurable (birkhoffMax f g n) μ := by fun_prop
  have hs := hg₁.nullMeasurableSet_support
  calc
    0 = ∫ x, birkhoffMax f g n x ∂μ - ∫ x, birkhoffMax f g n (f x) ∂μ := by
      rw [← integral_map hf.aemeasurable (hf.map_eq.symm ▸ hg₁), hf.map_eq, sub_self]
    _ ≤ ∫ x, (birkhoffMax f g n).support.indicator g x + birkhoffMax f g n (f x) ∂μ -
        ∫ x, birkhoffMax f g n (f x) ∂μ := by
      gcongr
      exacts [by fun_prop, by fun_prop, fun x ↦ birkhoffMax_le_indicator_add_comp]
    _ = ∫ x in (birkhoffMax f g n).support, g x ∂μ := by
      rw [integral_add (hg.indicator₀ hs) (by fun_prop), integral_indicator₀ hs,
        add_sub_cancel_right]

end MeasurePreserving

noncomputable section BirkhoffSup

/-- The supremum of the Birkhoff sums of `g` along orbits of `f`. -/
def birkhoffSumSup (f : α → α) (g : α → ℝ) (x : α) : EReal :=
  ⨆ n, ↑(birkhoffSum f g n x)

lemma birkhoffSumSup_eq_iSup_birkhoffMax :
    birkhoffSumSup f g x = ⨆ n, ↑(birkhoffMax f g n x) := by
  simp [birkhoffMax, birkhoffSumSup, Pi.partialSups_apply, ← EReal.coe_orderEmbedding,
    ← map_partialSups]

end BirkhoffSup

lemma setOf_birkhoffSumSup_pos_eq_iUnion_birkhoffMax_support :
    {x | 0 < birkhoffSumSup f g x} = ⋃ n : ℕ, (birkhoffMax f g n).support := by
  simp_rw [birkhoffSumSup_eq_iSup_birkhoffMax, lt_iSup_iff, Set.ofPred_exists, EReal.coe_pos,
    birkhoffMax_nonneg.lt_iff_ne, Function.support, ne_comm]

section MeasurePreserving

variable {mα : MeasurableSpace α} (μ : Measure α)

section Real

variable {g : α → ℝ}

lemma tendsto_setIntegral_support_birkhoffMax
    (hf : QuasiMeasurePreserving f μ μ) (hg : Integrable g μ) :
    Tendsto (fun n ↦ ∫ x in (birkhoffMax f g n).support, g x ∂μ) atTop
    (𝓝 <| ∫ x in {x | 0 < birkhoffSumSup f g x}, g x ∂ μ) := by
  rw [setOf_birkhoffSumSup_pos_eq_iUnion_birkhoffMax_support]
  apply tendsto_setIntegral_of_monotone₀ _ _ hg.integrableOn
  · intros
    exact AEStronglyMeasurable.nullMeasurableSet_support (by measurability)
  · intro i j hij x hx
    have hx' : 0 < birkhoffMax f g i x := birkhoffMax_nonneg.lt_of_ne' hx
    exact (hx'.trans_le ((birkhoffMax f g).mono hij x)).ne'

/-- The integral of `g` over the set where `birkhoffSumSup f g` is positive is non-negative. -/
theorem setIntegral_birkhoffSumSup_nonneg
    (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    0 ≤ ∫ x in {x | 0 < birkhoffSumSup f g x}, g x ∂μ := by
  apply ge_of_tendsto' (tendsto_setIntegral_support_birkhoffMax μ hf.quasiMeasurePreserving hg)
  grind [setIntegral_support_birkhoffMax_nonneg]

end Real
end MeasurePreserving

end WP.Probability.BirkhoffVendor
