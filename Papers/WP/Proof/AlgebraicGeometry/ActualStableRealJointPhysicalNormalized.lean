import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalLabels

/-! Normalize the physical orbital formula, retaining each true exterior destination. -/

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


abbrev returnOrbits := physicalOrbits (trueReturns hS hd i σ)

def destinationMass (v : exitOrbits hS hd i σ) :=
  wordMass (seedWord v) (fun z =>
    ENNReal.ofReal (fourMarkedNormalizedGap (S.L i) (S.L (targetLabel hS hd i σ v).val) z.2))

def returnMass (v : returnOrbits hS hd i σ) :=
  wordMass (seedWord v)
    (fun z => ENNReal.ofReal (fourMarkedNormalizedGap (S.L i) 0 (total z)))

theorem denormalize_gap {x : ℝ} (hx : 0 < x) (y t : ℝ) :
    edge x y t = ENNReal.ofReal x * ENNReal.ofReal (fourMarkedNormalizedGap x y t) := by
  rw [edge,← ENNReal.ofReal_mul hx.le,fourMarkedNormalizedGap,ite_eq_right hx.ne',
    mul_div_cancel₀ _ hx.ne']

theorem destinationMass_scale (v : exitOrbits hS hd i σ) :
    wordMass (seedWord v) (exteriorGapWeight (S.L i)) =
      ENNReal.ofReal (S.L i) * destinationMass hS hd i σ v := by
  rw [destinationMass,wordMass,wordMass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [exteriorGapWeight,targetLabel_length hS hd i σ v x,denormalize_gap (hS i),mul_assoc]

theorem returnMass_scale (v : returnOrbits hS hd i σ) :
    wordMass (seedWord v) (inside (S.L i)) =
      ENNReal.ofReal (S.L i) * returnMass hS hd i σ v := by
  rw [returnMass,wordMass,wordMass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [inside,denormalize_gap (hS i),mul_assoc]

theorem actualWP_orbit_partition :
    actualWPModuliMeasure S.g S.n S.L Set.univ =
      (∑' v, destinationMass hS hd i σ v) +
      (2 : ℝ≥0∞)⁻¹ * ∑' v, returnMass hS hd i σ v := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (hS i)).ne' ENNReal.ofReal_ne_top).mp
  rw [← gapOrbitMass_eq hS hd i σ,gapOrbitMass,physicalOrbitMass,physicalOrbitMass]
  simp_rw [destinationMass_scale hS hd i σ,returnMass_scale hS hd i σ,ENNReal.tsum_mul_left]
  rw [mul_add,mul_left_comm (2 : ℝ≥0∞)⁻¹]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
