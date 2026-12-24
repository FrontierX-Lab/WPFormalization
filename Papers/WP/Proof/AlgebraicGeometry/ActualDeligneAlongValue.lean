import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneInducedNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedAdjunction

/-! The map on the conormal line applies the fundamental differential of the ideal. -/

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

theorem induced_local {U : X.Opens} {V : Y.Opens} (k : V ≤ f ⁻¹ᵁ U)
    (l : τ ⁻¹ᵁ V ≤ t ⁻¹ᵁ (σ ⁻¹ᵁ U)) (s : Γ(M,U)) :
    send t (induced σ τ f t e a) l (send σ (𝟙 _) le_rfl s) =
      send τ (𝟙 _) le_rfl (send f a k s) := by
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

open Sections

namespace Adjunction

variable {R S : Type} [CommRing R] [CommRing S]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of S)}
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
    (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)
    (σ : Spec (CommRingCat.of R) ⟶ X) (τ : Spec (CommRingCat.of S) ⟶ Y)
    (f : Y ⟶ X) (t : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (e : τ ≫ f = t ≫ σ)

local notation "K" => actualCanonicalModuleAtlasLine


theorem along_value (u : conormal σ ⟶ (Scheme.Modules.pullback σ).obj (K F))
    (hu : Along F σ u) {x : X} {U : X.Opens}
    (hU : IsAffineOpen U) (i : U ≤ (F x).originalOpen) (s : Γ(ideal σ,U)) :
    send σ u le_rfl s = send σ (𝟙 _) le_rfl
      (actualValuationAtlasDerivative F hU i ((inclusion σ).app U s)) := by
  unfold send
  rw [hu hU i s, onIdeal_apply]

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
