import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionFixed

/-! Naturality of the scheme tangent of a complex analytic arc. -/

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

variable {S T : Scheme.{0}} [IsAffine S] [IsAffine T]

theorem read_injective : Function.Injective (read (S := T)) := by
  intro t u h
  apply (cancel_mono T.toSpecΓ).mp
  rw [to_spec,to_spec,h]

theorem point_zero {a : Model e → Point S} {x : Model e} (ha : AnalyticPoints a x) :
    point ha 0 = base ≫ a x := by
  apply read_injective
  apply RingHom.ext
  intro r
  rw [point_value,map_zero]
  have h : read (base ≫ a x) = (algebraMap ℂ dual).comp (complexPointEval (a x)) := by
    unfold read complexPointEval
    rw [Scheme.Hom.comp_appTop,Category.assoc,base,Spec.algebraMap,Scheme.ΓSpecIso_naturality]
    rfl
  rw [h]
  rfl

theorem push {a : Model e → Point S} {x : Model e} (ha : AnalyticPoints a x)
    {b : Model d → Point T} {y : Model d} (hb : AnalyticPoints b y)
    (r : S ⟶ T) (g : Model e → Model d) (hg : DifferentiableAt ℂ g x) (hy : g x = y)
    (he : ∀ᶠ z in 𝓝 x, a z ≫ r = b (g z)) (v : Model e) :
    point ha v ≫ r = point hb (fderiv ℂ g x v) := by
  subst y
  apply read_injective
  apply RingHom.ext
  intro s
  rw [read_comp,point_value,point_value]
  have h : (fun z => complexPointEval (a z) (r.appTop s)) =ᶠ[𝓝 x]
      ((fun z => complexPointEval (b z) s) ∘ g) := by
    filter_upwards [he] with z hz
    exact (DFunLike.congr_fun (eval_comp r (a z)) s).trans
      (congrArg (fun t => complexPointEval t s) hz)
  rw [h.eq_of_nhds,h.fderiv_eq (𝕜 := ℂ),fderiv_comp _ (hb.self_of_nhds s).differentiableAt hg]
  rfl

theorem point_comp {a : Model e → Point S} {x : Model e} (ha : AnalyticPoints a x)
    {b : Model e → Point T} (hb : AnalyticPoints b x) (r : S ⟶ T)
    (he : ∀ᶠ z in 𝓝 x, a z ≫ r = b z) (v : Model e) :
    point ha v ≫ r = point hb v := by
  rw [push ha hb r id differentiableAt_id rfl he,fderiv_id]
  rfl

end Jet


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
