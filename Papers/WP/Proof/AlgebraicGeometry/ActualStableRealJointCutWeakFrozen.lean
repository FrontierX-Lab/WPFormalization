import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakMoment

/-! The moving endpoint freezes at an invariant closed horizontal two-form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


private theorem wedge_pair (q : E →L[ℝ] ℝ) (θ : Alt d 1) (u v : E) :
    realModelOneWedge q θ ![u, v] = q u * θ ![v] - q v * θ ![u] := by
  rw [realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  simp [h₀, h₁, sub_eq_add_neg]


theorem level_horizontal (Q T : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (m t : ℝ)
    {τ : E} (hθ : θ ![τ] = 1) (hQ : ∀ v, Q ![τ, v] = -ζ v)
    (hT : ∀ v, T ![τ, v] = 0) (v : E) :
    levelForm Q T θ ζ m t ![τ, v] = 0 := by
  have hζ : ζ τ = 0 := by
    have h := swap_pair Q τ τ
    rw [hQ] at h
    linarith
  rw [levelForm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, hT, smul_zero, add_zero, hQ, wedge_pair, hθ]
  simp [hζ]

theorem level_closed {Q T : E → Alt d 2} {θ : E → Alt d 1} {μ : E → ℝ}
    {x : E} (hq : Differentials Q 0 x) (ht : Differentials θ T x)
    (hm : ContDiffAt ℝ 1 μ x) (t : ℝ) :
    Differentials (fun y => levelForm (Q y) (T y) (θ y) (fderiv ℝ μ y) (μ y) t) 0 x := by
  have hd := hq.add (ht.smul ((contDiffAt_const (c := t)).sub hm)).closed
  rw [add_zero] at hd
  refine hd.congr ?_ EventuallyEq.rfl
  filter_upwards [hm.eventually (by simp)] with y hy
  have he : fderiv ℝ (fun x => t - μ x) y = -fderiv ℝ μ y :=
    ((hy.differentiableAt one_ne_zero).hasFDerivAt.const_sub t).fderiv
  rw [Pi.add_apply, he]
  rfl

theorem level_change (Q T : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (m t : ℝ)
    (L : E →L[ℝ] E) :
    levelForm (Q.compContinuousLinearMap L) (T.compContinuousLinearMap L)
        (θ.compContinuousLinearMap L) (ζ.comp L) m t =
      (levelForm Q T θ ζ m t).compContinuousLinearMap L := by
  have he : realModelOneWedge (-(ζ.comp L)) (θ.compContinuousLinearMap L) =
      (realModelOneWedge (-ζ) θ).compContinuousLinearMap L := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    change _ = realModelOneWedge (-ζ) θ (L ∘ v)
    rw [realModelOneWedge_apply, realModelOneWedge_apply]
    rfl
  rw [levelForm, he]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
