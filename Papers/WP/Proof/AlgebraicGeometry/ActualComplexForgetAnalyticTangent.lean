import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDualProjection

/-! An analytic germ on an affine chart defines the corresponding tangent-valued point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Jet

open PencilSlice

variable {S T : Scheme.{0}}

def read (t : D ⟶ S) : Γ(S, ⊤) →+* dual :=
  (t.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of dual)).hom).hom

theorem read_comp (t : D ⟶ T) (f : T ⟶ S) (r : Γ(S, ⊤)) :
    read (t ≫ f) r = read t (f.appTop r) := by
  unfold read
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem read_red (t : D ⟶ T) : complexPointEval (red ≫ t) = quotient.comp (read t) := by
  unfold complexPointEval read
  rw [Scheme.Hom.comp_appTop,Category.assoc,red,sp,Scheme.ΓSpecIso_naturality]
  rfl

theorem to_spec (t : D ⟶ T) : t ≫ T.toSpecΓ = sp (read t) := by
  change t ≫ T.toSpecΓ = Spec.map (t.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of dual)).hom)
  rw [Scheme.toSpecΓ_naturality,Spec.map_comp,SpecMap_ΓSpecIso_hom]

def realize [IsAffine T] (a : Γ(T, ⊤) →+* dual) : D ⟶ T :=
  sp a ≫ T.isoSpec.inv

theorem read_realize [IsAffine T] (a : Γ(T, ⊤) →+* dual) : read (realize a) = a := by
  have h := to_spec (realize a)
  rw [realize,Category.assoc,← Scheme.isoSpec_hom,Iso.inv_hom_id,Category.comp_id] at h
  exact sp_inj h.symm

theorem read_ne (t : D ⟶ T) (r : Γ(T, ⊤)) (h : t.appTop r ≠ 0) : read t r ≠ 0 := by
  intro e
  apply h
  have he := congrArg (Scheme.ΓSpecIso (CommRingCat.of dual)).inv e
  change (Scheme.ΓSpecIso _).inv ((Scheme.ΓSpecIso _).hom (t.appTop r)) = _ at he
  rw [map_zero] at he
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of dual)).hom_inv_id
    (t.appTop r)).symm.trans he

variable {s : Model e → Point T} {x : Model e} (h : AnalyticPoints s x) (v : Model e)

def tangent (h : AnalyticPoints s x) (v : Model e) : Γ(T, ⊤) →+* dual where
  toFun r := (complexPointEval (s x) r,fderiv ℂ (fun z => complexPointEval (s z) r) x v)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_add' r p := TrivSqZeroExt.ext (map_add _ r p) (by
    have hr := (h.self_of_nhds r).differentiableAt
    have hp := (h.self_of_nhds p).differentiableAt
    simp only [TrivSqZeroExt.snd_add,map_add,fderiv_fun_add hr hp]
    rfl)
  map_mul' r p := TrivSqZeroExt.ext (map_mul _ r p) (by
    have hr := (h.self_of_nhds r).differentiableAt
    have hp := (h.self_of_nhds p).differentiableAt
    simp only [TrivSqZeroExt.snd_mul,map_mul,fderiv_fun_mul hr hp]
    simp [mul_comm])

variable [IsAffine T]

def point (h : AnalyticPoints s x) (v : Model e) : D ⟶ T := realize (tangent h v)

theorem point_red (h : AnalyticPoints s x) (v : Model e) : red ≫ point h v = s x := by
  apply eval_injective
  rw [read_red,point,read_realize]
  rfl

theorem point_value (h : AnalyticPoints s x) (v : Model e) (r : Γ(T, ⊤)) :
    read (point h v) r =
      (complexPointEval (s x) r, fderiv ℂ (fun z => complexPointEval (s z) r) x v) := by
  rw [point,read_realize]
  rfl

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
