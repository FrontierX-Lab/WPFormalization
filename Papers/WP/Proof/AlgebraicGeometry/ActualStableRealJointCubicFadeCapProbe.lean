import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapSample

/-! Project the local Stokes formula onto the coefficient of curvature degree two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d

variable {U : Set (RealModel d)} {Q T : RealModel d → Alt d 2}
    {η : RealModel d → Alt d 1} {w : RealModel d → ℝ}

theorem chart_bend_zero {a : ℝ} (ha : 0 < a) (hd : 1 < d) (ho : IsOpen U) (hw : Test w U)
    (hq : ∀ y ∈ U, Differentials Q 0 y) (ht : ∀ y ∈ U, Differentials η T y) :
    let F := fun y => bendLinear (Q y) (η y) (fderiv ℝ w y) (-T y) +
      w y * capSquare (Q y) (T y)
    Integrable F ∧ (∫ y, F y) = 0 := by
  intro F
  have h (i : Fin d) := chart_sample_zero (Nat.zero_lt_of_lt hd) ho hw hq ht (positiveNode a i)
  let g (i : Fin d) := chartSample Q T η w (positiveNode a i)
  have he : F = fun y => ∑ i : Fin d, probeWeight a 1 i * g i y := by
    funext y
    unfold F
    rw [← bendCoeff_one, ← probe_flux ha _ _ _ _ hd, ← probe_cap_square ha, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g chartSample
    rw [mul_add, mul_left_comm (w y)]
  have hi (i : Fin d) (_ : i ∈ Finset.univ) : Integrable fun y => probeWeight a 1 i * g i y :=
    (h i).1.const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun i _ => by
    rw [integral_const_mul, show (∫ y, g i y) = 0 from (h i).2, mul_zero]

theorem chart_bend_continuous {a : ℝ} (ha : 0 < a) (hd : 1 < d)
    {x : E} {ξ : E → E →L[ℝ] ℝ} (hq : Differentials Q 0 x)
    (ht : Differentials η T x) (hξ : ContinuousAt ξ x) :
    ContinuousAt (fun y => bendLinear (Q y) (η y) (ξ y) (-T y)) x := by
  simp_rw [← bendCoeff_one, ← probe_flux ha _ _ _ _ hd]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  have h := chart_flux_continuous hq (chart_scale ht (-positiveNode a i)) hξ
  simpa only [Pi.smul_apply, neg_smul, chart_flux_neg, smul_neg, neg_neg] using h.tendsto.neg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
