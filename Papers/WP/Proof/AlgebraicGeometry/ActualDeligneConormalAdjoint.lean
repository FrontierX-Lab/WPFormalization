import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalAdjoint

/-! The original conormal comparison on sections of the marked ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace Sections

variable {X Y S T : Scheme.{0}} (σ : S ⟶ X) (τ : T ⟶ Y)
    (f : Y ⟶ X) (t : T ⟶ S) (e : τ ≫ f = t ≫ σ)
    {U : X.Opens} {V : Y.Opens} (k : V ≤ f ⁻¹ᵁ U) (x : Γ(ideal σ,U))

theorem ideal_value :
    (show Γ(Y,V) from (inclusion τ).app V (send f (beta σ τ f t e) k x)) =
      f.appLE U V k ((inclusion σ).app U x) := by
  let E := Scheme.Modules.pullbackPushforwardAdjunction f
  have hUnit : E.homEquiv _ _ (WP.Geometry.GlobalConormal.unitPullbackIso f).hom =
      evaluation f := Equiv.apply_symm_apply _ _
  have h := congrArg (E.homEquiv _ _) (beta_inclusion σ τ f t e)
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, hUnit] at h
  let z := (E.homEquiv _ _ (beta σ τ f t e)).app U x
  have hz : (show Γ(Y,f ⁻¹ᵁ U) from (inclusion τ).app (f ⁻¹ᵁ U) z) =
      f.app U ((inclusion σ).app U x) :=
    congrArg (fun m : ideal σ ⟶ (Scheme.Modules.pushforward f).obj (unit Y) => m.app U x) h
  exact (PresheafOfModules.naturality_apply (inclusion τ).val (homOfLE k).op z).trans
    (congrArg (openCoefficientRestriction k) hz)

theorem conormal_value (h : ⊤ ≤ σ ⁻¹ᵁ U) (l : ⊤ ≤ τ ⁻¹ᵁ V) :
    send t (conormalMap σ τ f t e) (U := ⊤) (V := ⊤) le_rfl
      (send σ (𝟙 _) h x) =
    send τ (𝟙 _) l (send f (beta σ τ f t e) k x) := by
  rw [send_comp, send_comp]
  apply congr _ _ e.symm
  unfold compose conormalMap
  rw [CategoryTheory.Functor.map_id]
  let c := (Scheme.Modules.pullbackComp t σ).app (ideal σ)
  let d := (Scheme.Modules.pullbackComp τ f).app (ideal σ)
  let r := (Scheme.Modules.pullbackCongr e.symm).app (ideal σ)
  let w := (Scheme.Modules.pullback τ).map (beta σ τ f t e)
  change c.inv ≫ 𝟙 _ ≫ c.hom ≫ r.hom ≫ d.inv ≫ w = r.hom ≫ d.inv ≫ w ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc]

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
