import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalWords

/-! The same word sets compute the McShane sum on every marked surface of the slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

def exteriorGapWeight (x : ℝ) (z : ℝ × ℝ) := edge x z.1 z.2

theorem exteriorGap_measurable (x : ℝ) : Measurable (exteriorGapWeight x) := by
  have h : Continuous (fun z : ℝ × ℝ => fourMarkedBoundaryGap x z.1 z.2) := by
    simp_rw [fourMarkedBoundaryGap_eq_gapLogarithms,fourMarkedGapLogarithm]
    fun_prop (disch := intros; positivity)
  exact h.measurable.ennreal_ofReal

def physicalWordSum (U : Set S.Words) (f : ℝ × ℝ → ℝ≥0∞) (x : S.X) :=
  ∑' w : U, f (readWords x w.val)

theorem physicalWordSum_measurable (U : Set S.Words) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (physicalWordSum U f) := by
  let _ := countable_words S
  exact Measurable.tsum fun w : U => hf.comp (word_pair_measurable w.val)

variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)

abbrev trueExits : Set S.Words := Set.range (census hS hd i σ).edgeCode
abbrev trueReturns : Set S.Words := Set.range (census hS hd i σ).bendCode

theorem physical_census (x : S.X) :
    physicalWordSum (trueExits hS hd i σ) (exteriorGapWeight (S.L i)) x +
      (2 : ℝ≥0∞)⁻¹ * physicalWordSum (trueReturns hS hd i σ) (inside (S.L i)) x =
      ENNReal.ofReal (S.L i) := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  let D := census hS hd i ρ
  rw [trueExits,trueReturns,(census hS hd i σ).edge_stable D S.F,
    (census hS hd i σ).bend_stable D S.F]
  unfold physicalWordSum
  refine Eq.trans ?_ D.mcshane
  apply congrArg₂ (· + ·)
  · rw [← (Equiv.ofInjective D.edgeCode D.edgeCode_injective).tsum_eq]
    apply tsum_congr
    intro e
    change exteriorGapWeight (S.L i) (BasedPair.lengths ρ (D.signed_edge e).choose) = _
    rw [(D.signed_edge e).choose_spec.2]
    rfl
  apply congrArg ((2 : ℝ≥0∞)⁻¹ * ·)
  rw [← (Equiv.ofInjective D.bendCode D.bendCode_injective).tsum_eq]
  apply tsum_congr
  intro e
  change inside (S.L i) (BasedPair.lengths ρ (D.signed_bend e).choose) = _
  rw [(D.signed_bend e).choose_spec.2]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
