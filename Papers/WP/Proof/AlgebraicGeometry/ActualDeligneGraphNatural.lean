import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphEquationTest

/-! Base change of any adjunction defined by canonical differentials. -/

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
variable {S : Type} [CommRing S]
    {p : Y ⟶ pt R} {q : X ⟶ pt S}
    (s : pt R ⟶ Y) (r : Y ⟶ X) (l : X ⟶ Y) (x : pt S ⟶ pt R) (t : pt S ⟶ X)
    {U V : X.Opens} {W : Y.Opens} {T : (pt R).Opens}

open WP.Geometry.ModuleHomSheaf.Pullback

local notation "L" => actualCanonicalModuleAtlasLine

variable [X.IsSeparated] [Y.IsSeparated]
    (F : ∀ z : X, ActualRelativeCanonicalModuleFrame q z)
    (G : ∀ z : Y, ActualRelativeCanonicalModuleFrame p z)
    (u : conormal s ≅ (P s).obj (L G)) (hu : Along G s u.hom)
    (v : conormal t ≅ (P t).obj (L F)) (hv : Along F t v.hom)
    (a : (P r).obj (L F) ≅ L G) (ha : Preserves F G r a.hom)

include hu hv ha in
-- Compare the two actual maps on lifted equations inside simultaneous affine charts.
theorem natural_graph [IsClosedImmersion t] [(L F).IsQuasicoherent] [Smooth q]
    [IsClosedImmersion s] [IsAffineHom r]
    (hs : s ≫ p = 𝟙 _) (ht : t ≫ q = 𝟙 _) (hl : l ≫ r = 𝟙 _) (hp : l ≫ p = q ≫ x)
    (he : t ≫ l = x ≫ s) (e : x ≫ s ≫ r = t) :
    conormalMap s t l x he ≫ v.hom = (via s r x t F G u a e).hom := by
  apply test_values t F ht
  intro y U hy hU j
  let w := l (t y)
  have hw : r w = t y := congrArg (fun f : X ⟶ X => f (t y)) hl
  let T := (s ≫ r) ⁻¹ᵁ U
  have hT : IsAffineOpen T := hU.preimage (s ≫ r)
  have hT' : p w ∈ T := by
    have hh : t ≫ l ≫ p ≫ s ≫ r = t := by
      rw [← Category.assoc,he,Category.assoc,← Category.assoc s,hs,Category.id_comp,e]
    change y ∈ (t ≫ l ≫ p ≫ s ≫ r) ⁻¹ᵁ U
    rw [hh]
    exact hy
  let A := r ⁻¹ᵁ U ⊓ (p ⁻¹ᵁ T ⊓ (G w).originalOpen)
  have hA : w ∈ A := ⟨show r w ∈ U by rwa [hw], hT', (G w).originalOpen_mem⟩
  obtain ⟨_, ⟨W,hW,rfl⟩, hm, hww⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    hA A.isOpen
  have ha' : W ≤ A := hww
  let m := ha'.trans inf_le_left
  let b := (ha'.trans inf_le_right).trans inf_le_left
  let i := (ha'.trans inf_le_right).trans inf_le_right
  have j' : U ≤ (F (r w)).originalOpen := by rwa [hw]
  let B := U ⊓ l ⁻¹ᵁ W
  have hB : t y ∈ B := ⟨hy,hm⟩
  obtain ⟨_, ⟨V,hV,rfl⟩, ht', hv'⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    hB B.isOpen
  have hb' : V ≤ B := hv'
  let h := hb'.trans inf_le_left
  let d := hb'.trans inf_le_right
  have k : t ⁻¹ᵁ V ≤ x ⁻¹ᵁ (s ⁻¹ᵁ W) := by
    change t ⁻¹ᵁ V ≤ (x ≫ s) ⁻¹ᵁ W
    rw [← he]
    exact t.preimage_mono d
  refine ⟨V,h,ht',?_⟩
  intro z hz
  obtain ⟨f,hf⟩ := graph_equation s r hs hW m b le_rfl z
  refine ⟨send x (𝟙 _) k (send s (𝟙 _) le_rfl f), ?_, ?_⟩
  · exact evaluate_fibre s r l x t F v hv hl hp he hU j hV h d k m b le_rfl z hz f hf
  rw [actualValuationAtlasDerivative_compare F hU j j']
  exact evaluate_graph s r x t F G u hu a ha e hU j' (hU.preimage r) hW i hT k h m b
    le_rfl z f hf

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
