import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalPositive

/-! Strict positivity of individual physical orbital integrals. -/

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

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


theorem physicalGap_pos {x : ℝ} (hx : 0 < x) (y t : ℝ) :
    0 < fourMarkedNormalizedGap x y t := by
  have hm (a b : ℝ) (hab : a < b) :
      fourMarkedGapLogarithm a t < fourMarkedGapLogarithm b t := by
    unfold fourMarkedGapLogarithm
    apply Real.log_lt_log (by positivity)
    apply add_lt_add_right
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [fourMarkedNormalizedGap,ite_eq_right hx.ne']
  apply div_pos _ hx
  rw [fourMarkedBoundaryGap_eq_gapLogarithms]
  linarith [hm (-x + y) (x + y) (by linarith), hm (-x - y) (x - y) (by linarith)]

theorem normalizedGap_pos {x : ℝ} (hx : 0 ≤ x) (y t : ℝ) :
    0 < fourMarkedNormalizedGap x y t := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [fourMarkedNormalizedGap,ite_eq_left rfl,fourMarkedCuspGap]
    positivity
  exact physicalGap_pos h y t

theorem physicalWordMass_pos (w : S.Words) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ x, 0 < f x) : 0 < wordMass w f := by
  rw [← wordMass_eq w hf]
  apply (lintegral_pos_iff_support
    ((wordSeries_measurable w hf).comp S.section_exists.choose_spec.1)).mpr
  have hs : Function.support (fun q => wordSeries w f (S.section_exists.choose q)) = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    exact (lt_of_lt_of_le (hp _)
      (ENNReal.le_tsum (f := fun c : S.G ⧸ stabilizer S.G w =>
        f (readWords (c.out⁻¹ • S.section_exists.choose q) w)) ⟦(1 : S.G)⟧)).ne'
  exact hs.symm ▸ stableMass_pos S

theorem destinationMass_pos (v : exitOrbits hS hd i σ) :
    0 < destinationMass hS hd i σ v :=
  physicalWordMass_pos (seedWord v)
    (((fourMarkedNormalizedGap_measurable _ _).comp measurable_snd).ennreal_ofReal)
      fun _ => ENNReal.ofReal_pos.mpr (physicalGap_pos (hS i) _ _)

theorem returnMass_pos (v : returnOrbits hS hd i σ) :
    0 < returnMass hS hd i σ v :=
  physicalWordMass_pos (seedWord v) (((fourMarkedNormalizedGap_measurable _ _).comp
    (measurable_fst.add measurable_snd)).ennreal_ofReal)
      fun _ => ENNReal.ofReal_pos.mpr (physicalGap_pos (hS i) _ _)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
