import Papers.WP.Proof.Topology.PlanarPolarCylinder
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
set_option autoImplicit false
open Set
namespace WP.V5.Spectral.CuspDisk

/-- The original conformal cusp radius; the physical angular period is ONE. -/
def exponentialRay (a:ℝ) (ha:0<a):Ici (0:ℝ) ≃ₜ Ioc (0:ℝ) 1 where
  toFun u:=⟨Real.exp (-a*u.val),Real.exp_pos _,by
    rw [Real.exp_le_one_iff]; nlinarith [show 0≤u.val from u.property]⟩
  invFun r:=⟨-Real.log r.val/a,div_nonneg (neg_nonneg.mpr
    (Real.log_nonpos r.property.1.le r.property.2)) ha.le⟩
  left_inv u:=by
    apply Subtype.ext
    dsimp
    rw [Real.log_exp]
    field_simp
  right_inv r:=by
    apply Subtype.ext
    dsimp
    rw [show -a*(-Real.log r.val/a)=Real.log r.val by field_simp]
    exact Real.exp_log r.property.1
  continuous_toFun:=(Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).subtype_mk _
  continuous_invFun:=((continuous_subtype_val.log (fun r=>r.property.1.ne')).neg.div_const a).subtype_mk _

/-- This ray uses actual Euclidean upper-half-plane height y=Y+u,
not logarithmic hyperbolic depth, so the cusp metric is (Y+u)^(-2). -/
def physicalLogHeight (Y:ℝ) (hY:0<Y):Ici (0:ℝ) ≃ₜ Ici (Real.log Y) where
  toFun u:=⟨Real.log (Y+u.val),Real.log_le_log hY (by linarith [show 0≤u.val from u.property])⟩
  invFun h:=⟨Real.exp h.val-Y,sub_nonneg.mpr (by
    calc Y=Real.exp (Real.log Y):=(Real.exp_log hY).symm
         _≤Real.exp h.val:=Real.exp_le_exp.mpr h.property)⟩
  left_inv u:=by
    apply Subtype.ext
    change Real.exp (Real.log (Y+u.val))-Y=u.val
    rw [Real.exp_log (show 0<Y+u.val by linarith [show 0≤u.val from u.property])]
    ring
  right_inv h:=by
    apply Subtype.ext
    simp only [add_sub_cancel,Real.log_exp]
  continuous_toFun:=((continuous_const.add continuous_subtype_val).log
    (fun u=>ne_of_gt (by linarith [show 0≤u.val from u.property]:0<Y+u.val))).subtype_mk _
  continuous_invFun:=((Real.continuous_exp.comp continuous_subtype_val).sub continuous_const).subtype_mk _

/-- Literal exp(-2*pi*u) polar filling chart on the full physical cusp ray. -/
def cuspPolarDisk:(AddCircle (1:ℝ) × Ici (0:ℝ)) ≃ₜ
    WP.Topology.PlanarPolarCylinder.PuncturedDisk:=
  (((Homeomorph.neg (AddCircle (1:ℝ))).trans
    (AddCircle.homeomorphCircle one_ne_zero)).prodCongr
    (exponentialRay (2*Real.pi) (by positivity))).trans
      WP.Topology.PlanarPolarCylinder.radialDisk

@[simp] lemma cuspPolarDisk_norm (theta:AddCircle (1:ℝ)) (u:Ici (0:ℝ)):
    ‖(cuspPolarDisk (theta,u)).val‖=Real.exp (-2*Real.pi*u.val) := by
  have hh:(cuspPolarDisk (theta,u)).val=
      (Real.exp (-(2*Real.pi)*u.val):ℂ)*
        ((AddCircle.homeomorphCircle one_ne_zero (-theta)):ℂ):=rfl
  rw [hh,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Circle.norm_coe,mul_one]
  congr 1
  ring

/-- The source orientation is retained: z=exp(-2pi*u)*exp(-2pi*i*theta).
Inverse primitive/orientation conventions do not change this angular map. -/
lemma cuspPolarDisk_physical_coordinate (theta:ℝ) (u:Ici (0:ℝ)):
    (cuspPolarDisk ((theta:AddCircle (1:ℝ)),u)).val=
      (Real.exp (-2*Real.pi*u.val):ℂ)*Complex.exp ((-2*Real.pi*theta:ℝ)*Complex.I):=by
  have hh:(cuspPolarDisk ((theta:AddCircle (1:ℝ)),u)).val=
      (Real.exp (-(2*Real.pi)*u.val):ℂ)*
      ((AddCircle.homeomorphCircle one_ne_zero (- (theta:AddCircle (1:ℝ)))):ℂ):=rfl
  rw [hh]
  have ha:-(theta:AddCircle (1:ℝ))=((-theta:ℝ):AddCircle (1:ℝ)):=by simp
  rw [ha,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  congr 2 <;> push_cast <;> ring

lemma cuspPolarDisk_boundary (theta:AddCircle (1:ℝ)):
    ‖(cuspPolarDisk (theta,⟨0,by simp⟩)).val‖=1 :=by
  rw [cuspPolarDisk_norm]
  simp

lemma cuspPolarDisk_interior (theta:AddCircle (1:ℝ)) (u:Ici (0:ℝ)):
    ‖(cuspPolarDisk (theta,u)).val‖<1 ↔ 0<u.val :=by
  rw [cuspPolarDisk_norm,Real.exp_lt_one_iff]
  constructor
  · intro h; nlinarith [Real.pi_pos]
  · intro h; nlinarith [Real.pi_pos]

end WP.V5.Spectral.CuspDisk
