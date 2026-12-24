import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryStandard

/-! The positive Hermitian square gives invertible real coordinates. -/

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

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

namespace Boundary
open SmoothCurves SmoothCurves.PositiveLevi Matrix
open scoped MatrixOrder ComplexOrder

variable {d : ℕ} {A B : Alt d 2}
local notation "J" => SmoothCurves.rotation d
local notation "X" => RealModel d

theorem normalize_levi (ha : ∀ u : X, u ≠ 0 → 0 < A ![u,J u])
    (hi : ∀ u v, A ![J u,J v] = A ![u,v]) :
    ∃ e : X ≃L[ℝ] X, A = (standard d).compContinuousLinearMap e.toContinuousLinearMap ∧
      ∀ u, e (J u) = J (e u) := by
  have hp (u : X) : 0 ≤ A ![u,J u] := by
    by_cases hu : u = 0
    · subst u
      rw [map_zero]
      linarith [swap_pair A 0 0]
    exact (ha u hu).le
  have hform : (form A hi).IsPosSemidef := by
    rw [LinearMap.isPosSemidef_def,LinearMap.isNonneg_def]
    refine ⟨⟨pair_star A hi⟩,fun x => Complex.nonneg_iff.mpr ⟨hp _,?_⟩⟩
    change 0 = A ![(complexify d).symm x,(complexify d).symm x]
    linarith [swap_pair A ((complexify d).symm x) ((complexify d).symm x)]
  obtain ⟨T,hT⟩ := factor _ hform
  let c := complexify d
  let L := c.symm.toContinuousLinearMap.comp
    ((T.toContinuousLinearMap.restrictScalars ℝ).comp c.toContinuousLinearMap)
  have hL (u : X) : complexify d (L u) = T (complexify d u) := c.apply_symm_apply _
  have hJ (u : X) : L (J u) = J (L u) := by
    apply (complexify d).injective
    rw [hL,complex_rotation,map_smul,complex_rotation,hL]
  have hA (u v : X) : standard d ![L u,L v] = A ![u,v] := by
    rw [standard_complex,hL,hL,← hT]
    change bilinear A ((complexify d).symm (complexify d u))
      ((complexify d).symm (complexify d v)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hk : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change L u = 0 at hu
    by_contra h
    have ht := ha u h
    rw [← hA,hJ,hu,map_zero] at ht
    linarith [swap_pair (standard d) 0 0]
  have hr := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  refine ⟨ContinuousLinearEquiv.ofBijective L hk hr,?_,hJ⟩
  ext v
  rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl]
  change _ = standard d (L ∘ ![v 0,v 1])
  rw [show L ∘ ![v 0,v 1] = ![L (v 0),L (v 1)] by funext i; fin_cases i <;> rfl,hA]

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
