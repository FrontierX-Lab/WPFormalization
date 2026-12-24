import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAlongValue
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationAtlasBaseDifferential

/-! Differential adjunction is natural for cartesian changes of the canonical atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open TopologicalSpace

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

def Preserves (b : (Scheme.Modules.pullback f).obj (K F) ⟶ K G) : Prop :=
  ∀ {y : Y} {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U)
    (_ : IsAffineOpen (f ⁻¹ᵁ U)) (hV : IsAffineOpen V)
    (i : U ≤ (F (f y)).originalOpen) (j : V ≤ (G y).originalOpen)
    (k : V ≤ f ⁻¹ᵁ U) (a : Γ(X,U)),
      send f b k (actualValuationAtlasDerivative F hU i a) =
        actualValuationAtlasDerivative G hV j (f.appLE U V k a)

theorem natural [IsAffineHom f]
    (b : (Scheme.Modules.pullback f).obj (K F) ⟶ K G) (hb : Preserves F G f b)
    (u : conormal σ ⟶ (Scheme.Modules.pullback σ).obj (K F)) (hu : Along F σ u)
    (v : conormal τ ⟶ (Scheme.Modules.pullback τ).obj (K G)) (hv : Along G τ v) :
    conormalMap σ τ f t e ≫ v =
      (Scheme.Modules.pullback t).map u ≫ induced σ τ f t e b := by
  apply induced_test σ τ f t e (beta σ τ f t e) b u v
  intro U z
  let y := τ z.val
  let T := U ⊓ (F (f y)).originalOpen
  have hT : f y ∈ T := ⟨z.property,(F (f y)).originalOpen_mem⟩
  obtain ⟨_, ⟨W,hW,rfl⟩, hm, hw⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    hT T.isOpen
  have hw' : W ≤ T := hw
  let V := f ⁻¹ᵁ W ⊓ (G y).originalOpen
  let hp := hW.preimage f
  let hV := hp.inf (G y).originalOpen_isAffine
  let i := hw'.trans inf_le_right
  have j : V ≤ (G y).originalOpen := inf_le_right
  have k : V ≤ f ⁻¹ᵁ W := inf_le_left
  refine ⟨W,hw'.trans inf_le_left,V,k,⟨hm,(G y).originalOpen_mem⟩,?_⟩
  intro s l
  rw [along_value G τ v hv hV j, along_value F σ u hu hW i,
    induced_local σ τ f t e b k l, hb hW hp hV i j k]
  exact congrArg (fun a : Γ(Y,V) => send τ (𝟙 _) le_rfl
    (actualValuationAtlasDerivative G hV j a)) (ideal_value σ τ f t e k s)

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
