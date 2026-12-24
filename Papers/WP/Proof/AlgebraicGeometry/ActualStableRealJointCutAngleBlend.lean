import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSectionVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeRing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakAngular

/-! Interpolate the connection on the annulus while retaining horizontal level forms. -/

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


private theorem blend_wedge_pair (q : E →L[ℝ] ℝ) (θ : Alt d 1) (u v : E) :
    realModelOneWedge q θ ![u, v] = q u * θ ![v] - q v * θ ![u] := by
  rw [realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  simp [h₀, h₁, sub_eq_add_neg]


def blendOne (θ β : Alt d 1) (u : ℝ) :=
  (1 - u) • θ + u • β

def blendTwo (θ β : Alt d 1) (T B : Alt d 2) (u : ℝ) (ζ : E →L[ℝ] ℝ) :=
  (realModelOneWedge (-ζ) θ + (1 - u) • T) + (realModelOneWedge ζ β + u • B)

theorem blend_direction (θ β : Alt d 1) (T B : Alt d 2) (u : ℝ) (ζ : E →L[ℝ] ℝ)
    {τ : E} (hζ : ζ τ = 0) (hθ : θ ![τ] = β ![τ])
    (hT : ∀ v, T ![τ, v] = 0) (hB : ∀ v, B ![τ, v] = 0) :
    blendOne θ β u ![τ] = θ ![τ] ∧ ∀ v, blendTwo θ β T B u ζ ![τ, v] = 0 := by
  constructor
  · simp only [blendOne, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, hθ]
    ring
  intro v
  simp only [blendTwo, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, blend_wedge_pair, _root_.neg_apply, hζ, hθ, hT, hB]
  ring

theorem blend_pair {θ β : E → Alt d 1} {T B : E → Alt d 2} {u : E → ℝ}
    {x : E} (ht : Differentials θ T x) (hb : Differentials β B x)
    (hu : ContDiffAt ℝ 1 u x) :
    Differentials (fun y => blendOne (θ y) (β y) (u y))
      (fun y => blendTwo (θ y) (β y) (T y) (B y) (u y) (fderiv ℝ u y)) x := by
  refine ((ht.smul ((contDiffAt_const (c := (1 : ℝ))).sub hu)).add
    (hb.smul hu)).congr EventuallyEq.rfl ?_
  filter_upwards [hu.eventually (by simp)] with y hy
  have he : fderiv ℝ (fun z => 1 - u z) y = -fderiv ℝ u y :=
    ((hy.differentiableAt one_ne_zero).hasFDerivAt.const_sub 1).fderiv
  rw [Pi.add_apply, he]
  rfl

theorem blend_pull (θ β : Alt d 1) (T B : Alt d 2) (u : ℝ) (ζ : E →L[ℝ] ℝ)
    (L : E →L[ℝ] E) :
    blendTwo (θ.compContinuousLinearMap L) (β.compContinuousLinearMap L)
      (T.compContinuousLinearMap L) (B.compContinuousLinearMap L) u (ζ.comp L) =
      (blendTwo θ β T B u ζ).compContinuousLinearMap L := by
  have h₁ : realModelOneWedge (-(ζ.comp L)) (θ.compContinuousLinearMap L) =
      (realModelOneWedge (-ζ) θ).compContinuousLinearMap L := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    change _ = realModelOneWedge (-ζ) θ (L ∘ v)
    rw [realModelOneWedge_apply, realModelOneWedge_apply]
    rfl
  have h₂ : realModelOneWedge (ζ.comp L) (β.compContinuousLinearMap L) =
      (realModelOneWedge ζ β).compContinuousLinearMap L := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    change _ = realModelOneWedge ζ β (L ∘ v)
    rw [realModelOneWedge_apply, realModelOneWedge_apply]
    rfl
  rw [blendTwo, h₁, h₂]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
