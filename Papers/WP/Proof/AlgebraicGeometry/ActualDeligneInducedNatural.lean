import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSendExt
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAlongSectionTransport

/-! An equality criterion for two maps between pairs of restrictions to sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open TopologicalSpace

namespace Sections

variable {X Y S T : Scheme.{0}} (σ : S ⟶ X) (τ : T ⟶ Y)
    (f : Y ⟶ X) (t : T ⟶ S) (e : τ ≫ f = t ≫ σ)
    {M : X.Modules} {N : Y.Modules} (a : (Scheme.Modules.pullback f).obj M ⟶ N)

theorem induced_test {M' : X.Modules} {N' : Y.Modules}
    (b : (Scheme.Modules.pullback f).obj M' ⟶ N')
    (u : (Scheme.Modules.pullback σ).obj M ⟶ (Scheme.Modules.pullback σ).obj M')
    (v : (Scheme.Modules.pullback τ).obj N ⟶ (Scheme.Modules.pullback τ).obj N')
    (h : ∀ U : X.Opens, ∀ z : ↥((τ ≫ f) ⁻¹ᵁ U),
      ∃ W : X.Opens, W ≤ U ∧ ∃ (V : Y.Opens) (k : V ≤ f ⁻¹ᵁ W), τ z.val ∈ V ∧
      ∀ (x : Γ(M,W)) (l : τ ⁻¹ᵁ V ≤ t ⁻¹ᵁ (σ ⁻¹ᵁ W)),
        send τ v le_rfl (send f a k x) =
          send t (induced σ τ f t e b) l (send σ u le_rfl x)) :
    induced σ τ f t e a ≫ v =
      (Scheme.Modules.pullback t).map u ≫ induced σ τ f t e b := by
  let C := (Scheme.Modules.pullbackComp t σ).app M
  let r := (Scheme.Modules.pullbackCongr e.symm).app M
  apply (cancel_epi C.inv).mp
  let K := compose σ u t (induced σ τ f t e b)
  have d : r.hom ≫ compose f a τ v = K := by
    apply (cancel_epi r.inv).mp
    rw [Iso.inv_hom_id_assoc]
    apply send_ext
    intro U z
    obtain ⟨W,hw,V,k,hz,hs⟩ := h U z
    refine ⟨W,hw,τ ⁻¹ᵁ V,τ.preimage_mono k,hz,?_⟩
    intro x
    have l : τ ⁻¹ᵁ V ≤ t ⁻¹ᵁ (σ ⁻¹ᵁ W) := by
      change τ ⁻¹ᵁ V ≤ (t ≫ σ) ⁻¹ᵁ W
      rw [← e]
      exact τ.preimage_mono k
    have hh := hs x l
    rw [send_comp, send_comp] at hh
    refine hh.trans ?_
    apply congr _ _ e.symm
    change K = r.hom ≫ r.inv ≫ K
    rw [Iso.hom_inv_id_assoc]
  unfold induced
  change C.inv ≫ (C.hom ≫ r.hom ≫ _) ≫ v = K
  rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc]
  exact d

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
