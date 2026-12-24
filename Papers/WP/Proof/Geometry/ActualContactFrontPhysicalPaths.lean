import Papers.WP.Proof.Geometry.ActualContactFermiMotion

/-! The physical advanced waist and shortened bridge are actual projected
paths on the original orbit quotient, with exact endpoint and period laws. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

private theorem contact_fermiPoint_zero_axis (t : ℝ) : fermiPoint 0 t = axis t := by
  apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint,axis]

/-- Physical motion of one whole marked waist towards its original first
contact front. The longitudinal variable is actual length. -/
def advancingWaist (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (r u : ℝ) :
    C(ℝ × unitInterval, OrbitSurface Γ) :=
  ⟨fun p => OrbitSurface.projection Γ
      ((axialFermiChart A hA).symm (r*(p.2 : ℝ),(u+p.1) / translationLength A)),
    (OrbitSurface.continuous_projection Γ).comp ((axialFermiChart A hA).symm.continuous.comp
      (by fun_prop))⟩

omit [DiscreteTopology ↥Γ] in
/-- At time zero the original marked waist is preserved pointwise. -/
theorem advancingWaist_start
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (r u t : ℝ) :
    advancingWaist Γ A hA r u (t,0) =
      OrbitSurface.projection Γ (hyperbolicAxis A hA (u+t)) := by
  change OrbitSurface.projection Γ
      ((axialFermiChart A hA).symm (r*0,(u+t) / translationLength A)) = _
  rw [mul_zero]
  have hEq : (axialFermiChart A hA).symm (0,(u+t) / translationLength A) =
      conjugator A hA • fermiPoint 0 (u+t) := by
    apply (axialFermiChart A hA).injective
    rw [Homeomorph.apply_symm_apply]
    have h := axialFermiChart_frame A hA (0,(u+t) / translationLength A)
    rw [mul_div_cancel₀ _ (translationLength_pos A hA).ne'] at h
    exact h.symm
  rw [hEq,contact_fermiPoint_zero_axis]
  rfl

omit [DiscreteTopology ↥Γ] in
/-- At every moving time the identical physical deck period closes the
advanced waist in the original quotient. -/
theorem advancingWaist_period
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (hΓ : A ∈ Γ) (r u : ℝ) (s : unitInterval) :
    Function.Periodic (fun t => advancingWaist Γ A hA r u (t,s)) (translationLength A) := by
  intro t
  let e := axialFermiChart A hA
  let z := e.symm (r*(s : ℝ),(u+t) / translationLength A)
  have h : e.symm (r*(s : ℝ),(u+(t+translationLength A)) / translationLength A) = A • z := by
    apply e.injective
    rw [e.apply_symm_apply,show A • z = (A ^ (1 : ℤ)) • z by rw [zpow_one],
      axialFermiChart_zpow]
    change (r*(s : ℝ),(u+(t+translationLength A)) / translationLength A) =
      ((e z).1,(e z).2 + (1 : ℤ))
    rw [e.apply_symm_apply]
    apply Prod.ext
    · rfl
    · change (u+(t+translationLength A)) / translationLength A =
        (u+t) / translationLength A + ((1 : ℤ) : ℝ)
      push_cast
      have hne := (translationLength_pos A hA).ne'
      field_simp
      ring
  change OrbitSurface.projection Γ (e.symm (r*(s : ℝ),(u+(t+translationLength A)) /
    translationLength A)) = OrbitSurface.projection Γ z
  rw [h]
  exact OrbitSurface.projection_smul Γ ⟨A,hΓ⟩ z

/-- The final projected front is controlled by its exact Fermi density. -/
theorem advancingWaist_final_lipschitz
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (r u : ℝ) :
    LipschitzWith ⟨Real.cosh r,(Real.cosh_pos r).le⟩
      (fun t => advancingWaist Γ A hA r u (t,1)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (LipschitzWith.dist_le_mul
    (actual_fermi_front_path_lipschitz A hA r u) x y)
  let f (t : ℝ) := (axialFermiChart A hA).symm (r,(u+t) / translationLength A)
  have h' := (OrbitSurface.dist_projection_le Γ (f x) (f y)).trans h
  have hOne : ((1 : unitInterval) : ℝ) = 1 := rfl
  simpa only [advancingWaist,ContinuousMap.coe_mk,hOne,mul_one,f] using h'

/-- Shorten the original bridge symmetrically. It is identical at time zero
and collapses to its original midpoint at time one. -/
def retractingContactBridge (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) :
    C(ℝ × unitInterval, OrbitSurface Γ) :=
  ⟨fun p => OrbitSurface.projection Γ (a (ell*(p.2 : ℝ)/2+(1-(p.2 : ℝ))*p.1)),
    (OrbitSurface.continuous_projection Γ).comp (ha.continuous.comp (by fun_prop))⟩

omit [DiscreteTopology ↥Γ] in
theorem retractingContactBridge_start (a : ℝ → ℍ) (ha : Isometry a) (ell t : ℝ) :
    retractingContactBridge Γ a ha ell (t,0) = OrbitSurface.projection Γ (a t) := by
  change OrbitSurface.projection Γ (a (ell*0/2+(1-0)*t)) = _
  rw [mul_zero,zero_div,sub_zero,one_mul,zero_add]

omit [DiscreteTopology ↥Γ] in
theorem retractingContactBridge_finish (a : ℝ → ℍ) (ha : Isometry a) (ell t : ℝ) :
    retractingContactBridge Γ a ha ell (t,1) = OrbitSurface.projection Γ (a (ell/2)) := by
  change OrbitSurface.projection Γ (a (ell*1/2+(1-1)*t)) = _
  rw [mul_one,sub_self,zero_mul,add_zero]

omit [DiscreteTopology ↥Γ] in
/-- The two starting endpoints follow the corresponding original radial
half of the actual bridge. -/
theorem advancingWaist_first_contact_endpoint
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (a : ℝ → ℍ) (ha : Isometry a) (u ell : ℝ) (hEll : 0 < ell)
    (hStart : hyperbolicAxis A hA u = a 0)
    (hClosest : ∀ w, ell ≤ dist (hyperbolicAxis A hA w) (a ell)) (s : unitInterval) :
    advancingWaist Γ A hA ((axialFermiChart A hA (a ell)).1/2) u (0,s) =
      retractingContactBridge Γ a ha ell (0,s) := by
  let e := axialFermiChart A hA
  let t := ell*(s : ℝ)/2
  have ht : t ∈ Icc 0 ell := by
    have h := mul_le_mul_of_nonneg_left s.property.2 hEll.le
    refine ⟨div_nonneg (mul_nonneg hEll.le s.property.1) (by norm_num),?_⟩
    dsimp [t]
    linarith
  have hRad := (actual_minimizing_contact_fermi_radial A hA a ha u ell hEll hStart hClosest).2 t ht
  change OrbitSurface.projection Γ (e.symm ((e (a ell)).1/2*(s : ℝ),(u+0) /
    translationLength A)) = OrbitSurface.projection Γ (a (t+(1-(s : ℝ))*0))
  rw [add_zero,mul_zero,add_zero]
  apply congrArg (OrbitSurface.projection Γ)
  apply e.injective
  rw [e.apply_symm_apply,hRad]
  dsimp [t]
  apply Prod.ext
  · change (e (a ell)).1/2*(s : ℝ) = (e (a ell)).1 * (ell*(s : ℝ)/2/ell)
    field_simp [hEll.ne']
  · rfl

end WP.V5.Stage1.FermiCollar
