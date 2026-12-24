import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphEquations

/-! Local transport of sections through restriction along a graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "δ" => actualValuationAtlasDerivative
open Adjunction Sections WP.Geometry.SectionConormal.Comparison
open Opposite KaehlerDifferential

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}

open WP.Geometry.ModuleHomSheaf.Pullback

section

variable {M M' : X.Modules} {N N' : Y.Modules}
    (f : Y ⟶ X) (a : (P f).obj M ⟶ N) {U : X.Opens} {V : Y.Opens}

theorem post (b : N ⟶ N') (k : V ≤ f ⁻¹ᵁ U) (x : Γ(M,U)) :
    b.app V (send f a k x) = send f (a ≫ b) k x := by
  unfold send
  rw [CategoryTheory.Adjunction.homEquiv_naturality_right]
  let d := (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) a).app U x
  exact (PresheafOfModules.naturality_apply b.val (homOfLE k).op d)

theorem pre (b : M' ⟶ M) (k : V ≤ f ⁻¹ᵁ U) (x : Γ(M',U)) :
    send f ((P f).map b ≫ a) k x = send f a k (b.app U x) := by
  unfold send
  rw [CategoryTheory.Adjunction.homEquiv_naturality_left]
  rfl

theorem pre_map (b : M' ⟶ M) (k : V ≤ f ⁻¹ᵁ U) (x : Γ(M',U)) :
    send f ((P f).map b) k x = send f (𝟙 _) k (b.app U x) := by
  rw [← pre, Category.comp_id]

end

section

variable {S : Type} [CommRing S]
    (s : pt R ⟶ Y) (r : Y ⟶ X) (x : pt S ⟶ pt R) (t : pt S ⟶ X)
    (e : x ≫ s ≫ r = t)
    {M : X.Modules} {N : Y.Modules}
    (a : (P r).obj M ≅ N) {U : X.Opens} {W : Y.Opens} {Z : (pt S).Opens}

theorem retract (k : W ≤ r ⁻¹ᵁ U) (h : Z ≤ x ⁻¹ᵁ (s ⁻¹ᵁ W)) (j : Z ≤ t ⁻¹ᵁ U)
    (z : Γ(M,U)) :
    send x ((P x).map ((P s).map a.inv ≫ ((Scheme.Modules.pullbackComp s r).app M).hom) ≫
      ((Scheme.Modules.pullbackComp x (s ≫ r)).app M).hom ≫
      ((Scheme.Modules.pullbackCongr e).app M).hom) h
      (send s (𝟙 _) le_rfl (send r a.hom k z)) =
    send t (𝟙 _) j z := by
  rw [pre, post, Category.id_comp, send_comp r a.hom s]
  have hf : compose r a.hom s
      ((P s).map a.inv ≫ ((Scheme.Modules.pullbackComp s r).app M).hom) = 𝟙 _ := by
    unfold compose
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact Iso.inv_hom_id ((Scheme.Modules.pullbackComp s r).app M)
  rw [hf,send_comp]
  apply Sections.congr _ _ e
  unfold compose
  rw [CategoryTheory.Functor.map_id]
  let c := (Scheme.Modules.pullbackComp x (s ≫ r)).app M
  let d := (Scheme.Modules.pullbackCongr e).app M
  change c.inv ≫ 𝟙 _ ≫ c.hom ≫ d.hom = d.hom ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id,Iso.inv_hom_id_assoc]

end

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
