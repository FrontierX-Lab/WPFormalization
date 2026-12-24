import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFNModel

/-! The physical angular density has an exact formula in any differentiable cuff chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

theorem waist_density {f : V → V} {x : V} (h : DifferentiableAt ℝ f x)
    (i : Fin d) (hl : 0 < f x (ordered d (.inl i))) (s : ℝ) :
    liouville ((waistForm d).compContinuousLinearMap (fderiv ℝ f x) +
      realModelOneWedge (s • fderiv ℝ (waistMoment i ∘ f) x) (angleForm (waistAngle i ∘ f) x)) =
      (1 + s) * liouville ((waistForm d).compContinuousLinearMap (fderiv ℝ f x)) := by
  have hθ : angleForm (waistAngle i ∘ f) x =
      (angleForm (waistAngle i) (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [angleForm, fderiv_comp x (angle_turn i hl).1 h]
    rfl
  have hd : s • fderiv ℝ (waistMoment i ∘ f) x =
      (s • fderiv ℝ (waistMoment i) (f x)).comp (fderiv ℝ f x) := by
    rw [fderiv_comp x (moment_deriv i _).differentiableAt h]
    rfl
  let A := fderiv ℝ f x
  let R := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin 2) A
  let β := realModelOneWedge (s • fderiv ℝ (waistMoment i) (f x))
    (angleForm (waistAngle i) (f x))
  rw [hd, hθ, ← one_wedge_pull]
  change liouville (R (waistForm d) + R β) = _
  rw [← map_add]
  change liouville (((waistForm d) + β).compContinuousLinearMap A) = _
  rw [liouville_pullback, liouville_pullback]
  unfold β
  rw [twist_density _ _ _ _ (angle_turn i hl).2 (moment_contraction i _) s]
  exact mul_left_comm _ _ _

namespace Holonomy.Goldman.Periods

variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
  {x : RealModel (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z" => coords F ∘ m
local notation "d₀" => WP.dimension g n
open Origin

theorem pull_waist (h : ContDiffAt ℝ 1 (Z) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w) :
    Ω = (waistForm d₀).compContinuousLinearMap (fderiv ℝ (Z) x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let A := fderiv ℝ (Z) x
  rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl, he]
  change _ = waistForm d₀ (A ∘ ![v 0, v 1])
  rw [show A ∘ ![v 0, v 1] = ![A (v 0), A (v 1)] by funext i; fin_cases i <;> rfl,
    waistForm_eval, cuffPairing]
  simp only [cuff_derivative F m _ (h.differentiableAt one_ne_zero), angle_coordinate F h,
    split_length, split_twist, A]

theorem cuff_density (h : ContDiffAt ℝ 1 (Z) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w) (i : Fin d₀) (s : ℝ) :
    liouville (Ω + realModelOneWedge (s • fderiv ℝ (fun y => cuff D i (m y) ^ 2 / 2) x)
      (angleForm (fun y => raw F (m y) i / cuff D i (m y)) x)) =
      (1 + s) * liouville Ω := by
  have hl (y) : (Z) y (ordered d₀ (.inl i)) = cuff D i (m y) := coords_cuff F i _
  have ht (y) : (Z) y (ordered d₀ (.inr i)) = raw F (m y) i := by
    change (split g n (coords F (m y))).2 i = _
    rw [coords, MeasurableEquiv.apply_symm_apply]
    rfl
  have hv : 0 < cuff D i (m x) := by
    rw [← chart_length F]
    exact (F.chart _).property _
  rw [pull_waist F h Ω he]
  have hm : waistMoment i ∘ (Z) = fun y => cuff D i (m y) ^ 2 / 2 :=
    funext fun y => by rw [Function.comp_apply, waistMoment, hl]
  have ha : waistAngle i ∘ (Z) = fun y => raw F (m y) i / cuff D i (m y) :=
    funext fun y => by rw [Function.comp_apply, waistAngle, ht, hl]
  rw [← ha, ← hm]
  apply waist_density (h.differentiableAt one_ne_zero) i _ s
  exact (hl x).symm ▸ hv

end Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
