import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularMovingTest

/-! Naturality of the graph comparison at a relatively smooth point. -/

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
variable {S : Type} [CommRing S] {Z : Scheme.{0}}
    {p : Y ⟶ pt R} {q : Z ⟶ pt S}
    (s : pt R ⟶ Y) (r : Y ⟶ X) (l : Z ⟶ Y) (x : pt S ⟶ pt R) (v : pt S ⟶ Z)
    (d : Z ⟶ X)
    {U : X.Opens} {V : Z.Opens} {W : Y.Opens} {T : (pt R).Opens}

variable {B : Type} [CommRing B] {π₀ : X ⟶ pt B}

open WP.Geometry.ModuleHomSheaf.Pullback
local notation "L" => actualCanonicalModuleAtlasLine

variable [X.IsSeparated] [Z.IsSeparated]
    (F : ∀ z : X, ActualRelativeCanonicalModuleFrame π₀ z)
    (H : ∀ z : Z, ActualRelativeCanonicalModuleFrame q z)
    (u : conormal v ≅ (P v).obj (L H)) (hu : Along H v u.hom)
    (a : (P d).obj (L F) ≅ L H) (ha : Preserves F H d a.hom)

variable [Y.IsSeparated]
    (G : ∀ z : Y, ActualRelativeCanonicalModuleFrame p z)
    (u' : conormal s ≅ (P s).obj (L G)) (hu' : Along G s u'.hom)
    (a' : (P r).obj (L F) ≅ L G) (ha' : Preserves F G r a'.hom)

set_option maxHeartbeats 1900000 in
-- Compare the two graph equations in compatible affine neighbourhoods of the test point.
include hu ha hu' ha' in
theorem regular_moving_natural {W : X.Opens} [Smooth (W.ι ≫ π₀)]
    (hW : ∀ y, (v ≫ d) y ∈ W)
    [IsAffineHom d] [IsAffineHom r]
    [IsClosedImmersion s] [Subsingleton ↥(pt S)]
    (hs : s ≫ p = 𝟙 _) (hl : l ≫ r = d) (hp : l ≫ p = q ≫ x)
    (he : v ≫ l = x ≫ s) (e : x ≫ s ≫ r = v ≫ d) :
    conormalMap s v l x he ≫ (direct v d F H u a).hom =
      (movingVia s r x (v ≫ d) F G u' a' e).hom := by
  apply regular_moving_test (v ≫ d) F hW
  intro y U hy hU j
  let w := l (v y)
  have hw : r w = (v ≫ d) y := congrArg (fun f : Z ⟶ X => f (v y)) hl
  let T := (s ≫ r) ⁻¹ᵁ U
  have hT : IsAffineOpen T := hU.preimage (s ≫ r)
  have hT' : p w ∈ T := by
    have hh : v ≫ l ≫ p ≫ s ≫ r = v ≫ d := by
      rw [← Category.assoc, he, Category.assoc, ← Category.assoc s, hs, Category.id_comp, e]
    change y ∈ (v ≫ l ≫ p ≫ s ≫ r) ⁻¹ᵁ U
    rw [hh]
    exact hy
  let A := r ⁻¹ᵁ U ⊓ (p ⁻¹ᵁ T ⊓ (G w).originalOpen)
  have hA : w ∈ A := ⟨show r w ∈ U by rwa [hw], hT', (G w).originalOpen_mem⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hm, hww⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    hA A.isOpen
  have h₁ : W ≤ A := hww
  let m := h₁.trans inf_le_left
  let b := (h₁.trans inf_le_right).trans inf_le_left
  let i := (h₁.trans inf_le_right).trans inf_le_right
  have j' : U ≤ (F (r w)).originalOpen := by rwa [hw]
  let E := l ⁻¹ᵁ W ⊓ (H (v y)).originalOpen
  have hE : v y ∈ E := ⟨hm, (H (v y)).originalOpen_mem⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hn, hn'⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    hE E.isOpen
  have h₂ : V ≤ E := hn'
  let k := h₂.trans inf_le_left
  let k' := h₂.trans inf_le_right
  have md : V ≤ d ⁻¹ᵁ U := by
    rw [← hl]
    exact k.trans (l.preimage_mono m)
  have hq : V ≤ q ⁻¹ᵁ (x ⁻¹ᵁ T) := by
    change V ≤ (q ≫ x) ⁻¹ᵁ T
    rw [← hp]
    exact k.trans (l.preimage_mono b)
  have hd : x ⁻¹ᵁ T ≤ (v ≫ d) ⁻¹ᵁ U := by rw [← e]; exact le_rfl
  have h₃ : (v ≫ d) ⁻¹ᵁ U ≤ v ⁻¹ᵁ V := by
    intro t _
    rw [Subsingleton.elim t y]
    exact hn
  have h₄ : (v ≫ d) ⁻¹ᵁ U ≤ x ⁻¹ᵁ (s ⁻¹ᵁ W) := by
    change _ ≤ (x ≫ s) ⁻¹ᵁ W
    rw [← he]
    exact h₃.trans (v.preimage_mono k)
  refine ⟨U, le_rfl, hy, ?_⟩
  intro z
  obtain ⟨f, hf⟩ := graph_equation s r hs hW m b le_rfl z
  refine ⟨send x (𝟙 _) h₄ (send s (𝟙 _) le_rfl f), ?_, ?_⟩
  · exact moving_lift s r l x v d F H u hu a ha hl hp he m b le_rfl k md hq hd
      hU hV j k' (hU.preimage d) (hT.preimage x) h₃ h₄ z f hf
  rw [actualValuationAtlasDerivative_compare F hU j j']
  exact moving_value s r x (v ≫ d) F G u' hu' a' ha' e hU j' (hU.preimage r) hW i hT
    h₄ le_rfl m b le_rfl z f hf

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
