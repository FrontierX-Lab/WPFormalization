import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneConormalAdjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionTrivialization

/-! Transporting the full restriction of a line to a marked section. -/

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
    {U : X.Opens} {V : Y.Opens} (k : V ≤ f ⁻¹ᵁ U)

variable {M : X.Modules} {N : Y.Modules} (a : (Scheme.Modules.pullback f).obj M ⟶ N)

def induced : (Scheme.Modules.pullback t).obj ((Scheme.Modules.pullback σ).obj M) ⟶
    (Scheme.Modules.pullback τ).obj N :=
  ((Scheme.Modules.pullbackComp t σ).app M).hom ≫
    ((Scheme.Modules.pullbackCongr e.symm).app M).hom ≫
    ((Scheme.Modules.pullbackComp τ f).app M).inv ≫
    (Scheme.Modules.pullback τ).map a

theorem induced_value (h : ⊤ ≤ σ ⁻¹ᵁ U) (l : ⊤ ≤ τ ⁻¹ᵁ V) (s : Γ(M,U)) :
    send t (induced σ τ f t e a) (U := ⊤) (V := ⊤) le_rfl
      (send σ (𝟙 _) h s) =
    send τ (𝟙 _) l (send f a k s) := by
  rw [send_comp, send_comp]
  apply congr _ _ e.symm
  unfold compose induced
  rw [CategoryTheory.Functor.map_id]
  let c := (Scheme.Modules.pullbackComp t σ).app M
  let d := (Scheme.Modules.pullbackComp τ f).app M
  let r := (Scheme.Modules.pullbackCongr e.symm).app M
  let w := (Scheme.Modules.pullback τ).map a
  change c.inv ≫ 𝟙 _ ≫ c.hom ≫ r.hom ≫ d.inv ≫ w = r.hom ≫ d.inv ≫ w ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc]

end Sections

namespace Coefficients

open Sections
variable {X : Scheme.{0}} {M : X.Modules} {ι : Type} (O : ι → X.Opens)
    (F : Frames M O) (hO : iSup O = ⊤)
    {R : Type} [CommRing R] (σ : Spec (CommRingCat.of R) ⟶ X)
    {i : ι} {U : X.Opens} (k : U ≤ O i) (h : ⊤ ≤ σ ⁻¹ᵁ U)

theorem evaluate_image (z : Γ(M,U)) :
    evaluate O F hO σ (Iso.refl _) (h.trans (σ.preimage_mono k))
      (send σ (𝟙 _) h z) =
    actualMarkedOpenEvaluation σ U h (actualOpenFrameSections (F i) k z) := by
  let a := actualRankOneFrame_pullback O F σ (Iso.refl _) hO i
  let s := (((Scheme.Modules.pullbackPushforwardAdjunction σ).homEquiv _ _) (𝟙 _)).app U z
  have he := actualOpenFrameSections_restrict a (σ.preimage_mono k) h s
  have hf := actualRankOneFrame_pullback_sections O F σ (Iso.refl _) hO k z
  change actualOpenFrameSections a (σ.preimage_mono k) s = _ at hf
  rw [hf] at he
  exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of R)).hom) he

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
