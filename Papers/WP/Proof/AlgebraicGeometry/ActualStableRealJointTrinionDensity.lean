import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSmoothRepresentatives

/-! Weighted chart densities on the trinion give a positive decomposition of the point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)


local notation "r₀" => (show 2 < 2 * 0 + 3 from by decide)
local notation "ground" => Spec (CommRingCat.of ℂ)

variable {N : ℕ} (U : (domains r₀).FiniteCover N) (Ω : FormTwo r₀)

theorem trinion_density (j : Fin N) (z : RealModel (WP.dimension 0 3)) :
    weightedDensity r₀ U Ω j z = (U.normalized (comparisons r₀) j).weight 0 := by
  let _ : Subsingleton (Model (WP.dimension 0 3)) := inferInstanceAs (Subsingleton (Model 0))
  let R := comparisons r₀
  let v := U.normalized R j
  let P := domains r₀
  have hz : z ∈ (Pieces.realDiagram R).chart v.target := by
    change complexify (WP.dimension 0 3) z ∈ (P v.target).coordinates.domain
    rw [Subsingleton.elim (complexify _ z) (P v.target).x]
    exact (P v.target).mem
  have h : (topForm r₀ Ω).val = (Pieces.realDiagram R).wedgeUnit := by
    change ((Pieces.realDiagram R).symplecticPower Ω 0).val = _
    rw [symplecticPower]
    rfl
  rw [weightedDensity,h]
  change v.realWeight z * (Pieces.realDiagram R).wedgeUnit.val v.target z _ /
    ((Nat.factorial 0 : ℕ) : ℝ) = _
  rw [(Pieces.realDiagram R).wedgeUnit_apply _ hz,Nat.factorial_zero,Nat.cast_one,
    div_one]
  change v.weight (complexify (WP.dimension 0 3) z) * 1 = _
  rw [mul_one]
  exact congrArg v.weight (Subsingleton.elim _ _)

theorem trinion_density_sum :
    (∑ j, ∫ z, weightedDensity r₀ U Ω j z) = 1 := by
  let P := domains r₀
  let R := comparisons r₀
  obtain ⟨i,_,_⟩ := (charts r₀).covers
    (originalRelativeTrinionStableFamily (𝟙 ground))
  refine Eq.trans ?_ (U.partition R (P i).mem)
  refine Finset.sum_congr rfl fun j _ => ?_
  let _ : IsEmpty (Fin (2 * WP.dimension 0 3)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Pieces.mass_trinion,Measure.volume_pi_eq_dirac (0 : RealModel (WP.dimension 0 3)),
    integral_dirac,trinion_density]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
