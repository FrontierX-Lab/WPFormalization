import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJointDensity

/-! The Jacobian of simultaneous angular corrections for distinct cuffs. -/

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

private theorem angle_disjoint (i j : Fin d) (hne : i ≠ j) {x : V}
    (h : 0 < x (ordered d (.inl i))) (r : ℝ) :
    angleForm (waistAngle i) x ![r • twist j] = 0 := by
  let t : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d (.inr i))
  let l : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d (.inl i))
  have hx : l x ≠ 0 := h.ne'
  have hg := t.hasFDerivAt.mul ((hasDerivAt_inv hx).hasFDerivAt.comp x l.hasFDerivAt)
  have hf : waistAngle i = ⇑t * ((fun y => y⁻¹) ∘ ⇑l) := by
    funext y
    exact div_eq_mul_inv _ _
  rw [hf, angle_apply, hg.fderiv]
  have ht : t (twist j) = 0 := by
    simp [t, twist, frame_apply, Pi.basisFun_apply, hne]
  have hl : l (twist j) = 0 := by simp [l, twist, frame_apply, Pi.basisFun_apply]
  simp [ht, hl]

variable {κ : Type} [Fintype κ]

theorem joint_waists (I : κ ↪ Fin d) {x : V}
    (h : ∀ i, 0 < x (ordered d (.inl (I i)))) (s : κ → ℝ) :
    liouville (waistForm d + ∑ i,
      realModelOneWedge (s i • fderiv ℝ (waistMoment (I i)) x)
        (angleForm (waistAngle (I i)) x)) =
      (∏ i, (1 + s i)) * liouville (waistForm d) := by
  let T := fun i => x (ordered d (.inl (I i))) • twist (I i)
  refine joint_density (waistForm d) T (fun i => fderiv ℝ (waistMoment (I i)) x)
    (fun i => angleForm (waistAngle (I i)) x)
    (fun i => (angle_turn _ (h i)).2) ?_ ?_ (fun i => moment_contraction _ _) s _
  · exact fun i j hij => angle_disjoint _ _ (I.injective.ne hij) (h i) _
  intro i j
  rw [(moment_deriv _ _).fderiv]
  simp [T, twist, frame_apply, Pi.basisFun_apply]

theorem joint_pull {f : V → V} {x : V} (h : DifferentiableAt ℝ f x)
    (I : κ ↪ Fin d) (hl : ∀ i, 0 < f x (ordered d (.inl (I i)))) (s : κ → ℝ) :
    liouville ((waistForm d).compContinuousLinearMap (fderiv ℝ f x) + ∑ i,
      realModelOneWedge (s i • fderiv ℝ (waistMoment (I i) ∘ f) x)
        (angleForm (waistAngle (I i) ∘ f) x)) =
      (∏ i, (1 + s i)) * liouville ((waistForm d).compContinuousLinearMap (fderiv ℝ f x)) := by
  let A := fderiv ℝ f x
  let R := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin 2) A
  let β := fun i => realModelOneWedge (s i • fderiv ℝ (waistMoment (I i)) (f x))
    (angleForm (waistAngle (I i)) (f x))
  have he (i) : realModelOneWedge (s i • fderiv ℝ (waistMoment (I i) ∘ f) x)
      (angleForm (waistAngle (I i) ∘ f) x) = R (β i) := by
    have hθ : angleForm (waistAngle (I i) ∘ f) x =
        (angleForm (waistAngle (I i)) (f x)).compContinuousLinearMap A := by
      apply ContinuousAlternatingMap.ext
      intro v
      rw [angleForm, fderiv_comp x (angle_turn _ (hl i)).1 h]
      rfl
    have hd : s i • fderiv ℝ (waistMoment (I i) ∘ f) x =
        (s i • fderiv ℝ (waistMoment (I i)) (f x)).comp A := by
      rw [fderiv_comp x (moment_deriv _ _).differentiableAt h]
      rfl
    rw [hd, hθ, ← one_wedge_pull]
    rfl
  simp_rw [he]
  change liouville (R (waistForm d) + ∑ i, R (β i)) = _
  rw [← map_sum, ← map_add]
  change liouville ((waistForm d + ∑ i, β i).compContinuousLinearMap A) = _
  rw [liouville_pullback, liouville_pullback]
  unfold β
  rw [joint_waists I hl s]
  exact mul_left_comm _ _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
