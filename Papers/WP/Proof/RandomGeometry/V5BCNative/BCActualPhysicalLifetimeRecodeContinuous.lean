import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourPhases
import Mathlib.Topology.Piecewise

/-! Varying the physical root phase and the rooted lifetime together
commutes with the genuine cyclic contour recoding. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- Extending the physical unit clock constantly outside its interval
is continuous for the compact-open topology. -/
theorem continuous_extendPhysicalUnitContour : Continuous (extendDurationPath zero_le_one) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(I, ℝ) × ℝ => z.1 (projIcc 0 1 zero_le_one z.2))
  have hclip : Continuous (fun z : C(I, ℝ) × ℝ => projIcc 0 1 zero_le_one z.2) :=
    continuous_projIcc.comp continuous_snd
  exact continuous_eval.comp (continuous_fst.prodMk hclip)

private abbrev Rooted := {e : C(ℝ, ℝ) // e ∈ rootedUnitContourLifetimes}

/-- The genuine real-time contour recoding is jointly continuous in
its original cyclic phase and a rooted nonnegative lifetime. -/
theorem continuous_recodeUnitContourLifetime_rooted :
    Continuous (fun z : I × Rooted => recodeUnitContourLifetime z.1 z.2.val) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := (I × Rooted) × ℝ
  let τ (z : X) : I := projIcc 0 1 zero_le_one z.2
  let r (z : X) : ℝ := z.1.1
  let e (z : X) : C(ℝ, ℝ) := z.1.2.val
  let a (z : X) : ℝ := r z + τ z
  let A : Set X := {z | a z ≤ 1}
  let F (z : X) := intervalLabelCost (e z) (r z) (a z)
  let G (z : X) := intervalLabelCost (e z) (r z) (a z - 1)
  have hτ : Continuous τ := continuous_projIcc.comp continuous_snd
  have hr : Continuous r := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have he : Continuous e := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have ha : Continuous a := hr.add (continuous_subtype_val.comp hτ)
  have hF : Continuous F := continuous_intervalLabelCost.comp (he.prodMk (hr.prodMk ha))
  have hG : Continuous G := continuous_intervalLabelCost.comp
    (he.prodMk (hr.prodMk (ha.sub continuous_const)))
  have hBoundary (z : X) (hz : z ∈ frontier A) : F z = G z := by
    have h : a z = 1 := frontier_le_subset_eq ha continuous_const hz
    have hEq : intervalLabelCost (e z) (r z) 1 = intervalLabelCost (e z) (r z) 0 :=
      intervalLabelCost_eq_of_equalContourPhases (e z) z.1.2.property
        (s := z.1.1) (s' := z.1.1) (t := 1) (t' := 0) rfl (by norm_num)
    change intervalLabelCost (e z) (r z) (a z) =
      intervalLabelCost (e z) (r z) (a z - 1)
    rwa [h, sub_self]
  have hEval : (fun z : X => (recodeUnitContourLifetime z.1.1 z.1.2.val) z.2) =
      A.piecewise F G := by
    funext z
    rw [recodeUnitContourLifetime, dite_eq_left z.1.2.property]
    change rerootedUnitContourLifetime (r z) (e z) (τ z) = _
    rw [rerootedUnitContourLifetime, rotatedUnitContourLabels_apply]
    change intervalLabelCost (e z) (r z) (finiteContourRotate z.1.1 (τ z)) = _
    by_cases h : a z ≤ 1
    · simp [finiteContourRotate, A, F, a, r, h]
    · simp [finiteContourRotate, A, G, a, r, h]
  change Continuous (fun z : X => (recodeUnitContourLifetime z.1.1 z.1.2.val) z.2)
  rw [hEval]
  exact hF.piecewise hBoundary hG

end WP.V5.Brownian.MeasuredReroot
