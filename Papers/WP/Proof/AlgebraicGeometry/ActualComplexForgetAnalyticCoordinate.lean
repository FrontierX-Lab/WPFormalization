import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAnalyticTangent

/-! The tangent map to affine space reads the Fréchet derivatives of its coordinates. -/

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

variable {T : Scheme.{0}} [IsAffine T] {s : Model e → Point T} {x : Model e}

theorem space_eval (h : AnalyticPoints s x) (v : Model e)
    (p : T ⟶ Space d) (f : Model e → Model d)
    (he : ∀ᶠ z in 𝓝 x, s z ≫ p = param (f z)) (a : MvPolynomial (Fin d) ℂ) :
    (Spec.preimage (point h v ≫ p)).hom a =
      (MvPolynomial.eval (f x) a,fderiv ℂ (fun z => MvPolynomial.eval (f z) a) x v) := by
  let m := point h v ≫ p
  let c := (Scheme.ΓSpecIso (Poly d)).inv a
  have e : (Spec.preimage m).hom a = read m c := by
    have h' := Scheme.ΓSpecIso_inv_naturality (Spec.preimage m)
    rw [Spec.map_preimage] at h'
    have h'' : (Scheme.ΓSpecIso (Poly d)).inv ≫
        m.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of dual)).hom = Spec.preimage m := by
      rw [← Category.assoc, ← h', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (ConcreteCategory.congr_hom h'' a).symm
  have hh : (fun z => complexPointEval (s z) (p.appTop c)) =ᶠ[𝓝 x]
      (fun z => MvPolynomial.eval (f z) a) := by
    filter_upwards [he] with z hz
    have hc := DFunLike.congr_fun (eval_comp p (s z)) c
    simp only [hz,param,complexPointEval,Scheme.ΓSpecIso_naturality] at hc
    change complexPointEval (s z) (p.appTop c) = MvPolynomial.eval (f z)
      ((Scheme.ΓSpecIso (Poly d)).hom c) at hc
    exact hc.trans (congrArg (MvPolynomial.eval (f z))
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (Poly d)).inv_hom_id a))
  change (Spec.preimage m).hom a = _
  rw [e,show m = _ from rfl,read_comp,point_value,hh.eq_of_nhds,hh.fderiv_eq]

theorem space_direction (h : AnalyticPoints s x) (v : Model e)
    (p : T ⟶ Space d) (f : Model e → Model d)
    (he : ∀ᶠ z in 𝓝 x, s z ≫ p = param (f z)) (hf : DifferentiableAt ℂ f x)
    (i : Fin d) :
    (Spec.preimage (point h v ≫ p)).hom (MvPolynomial.X i) = (f x i,fderiv ℂ f x v i) := by
  rw [space_eval h v p f he]
  simp only [MvPolynomial.eval_X,fderiv_apply hf]
  rfl

theorem zero_direction (h : AnalyticPoints s x) (v : Model e)
    (p : T ⟶ Space d) (f : Model e → Model d)
    (he : ∀ᶠ z in 𝓝 x, s z ≫ p = param (f z)) (hf : DifferentiableAt ℂ f x)
    (hw : point h v ≫ p = base ≫ param (f x)) : fderiv ℂ f x v = 0 := by
  funext i
  have hh := space_direction h v p f he hf i
  rw [hw,Spec.preimage_comp,base,Spec.algebraMap,Spec.preimage_map] at hh
  exact (congrArg TrivSqZeroExt.snd hh).symm

theorem exhaustive (h : AnalyticPoints s x) (p : T ⟶ Space e) [Etale p]
    (he : ∀ᶠ z in 𝓝 x, s z ≫ p = param z)
    (w : D ⟶ T) (hw : red ≫ w = s x) (hb : w ≫ p ≫ scalar e = base) :
    ∃ v, point h v = w := by
  let r := Spec.preimage (w ≫ p)
  let v : Model e := fun i => (r.hom (MvPolynomial.X i)).snd
  refine ⟨v,Jet.ext p ((point_red h v).trans hw.symm) ?_⟩
  apply Spec.preimage_injective
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    have hh := congrArg Spec.preimage hb
    rw [← Category.assoc,Spec.preimage_comp,scalar,base,Spec.algebraMap,
      Spec.preimage_map,Spec.preimage_map] at hh
    refine (space_eval h v p id he (MvPolynomial.C c)).trans ?_
    simp only [MvPolynomial.eval_C,fderiv_const_apply]
    exact (ConcreteCategory.congr_hom hh c).symm
  intro i
  have ha := congrArg Spec.preimage (show red ≫ (w ≫ p) = param x by
    rw [← Category.assoc,hw,he.self_of_nhds])
  rw [Spec.preimage_comp,red,sp,param,Spec.preimage_map,Spec.preimage_map] at ha
  rw [space_direction h v p id he differentiableAt_id]
  apply TrivSqZeroExt.ext
  · have hh : (r.hom (MvPolynomial.X i)).fst = MvPolynomial.eval x (MvPolynomial.X i) :=
      ConcreteCategory.congr_hom ha (MvPolynomial.X i)
    rw [MvPolynomial.eval_X] at hh
    exact hh.symm
  rw [fderiv_id]
  rfl

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
