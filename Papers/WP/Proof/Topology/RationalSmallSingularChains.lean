import Papers.WP.Proof.Topology.RationalSingularChainCoordinates
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

namespace WP.Topology.RationalSingularChains

abbrev inclusion {S : SSet.{0}} (A : S.Subcomplex) : chains A ⟶ chains S :=
  SSet.chainComplexMap A.ι coefficient

instance inclusion_mono {S : SSet.{0}} (A : S.Subcomplex) : Mono (inclusion A) :=
  inferInstanceAs (Mono (SSet.chainComplexMap (SSetPair.of A.ι).hom coefficient))

/-- Membership in the original image chain is exactly vanishing outside its simplex basis. -/
lemma mem_inclusion_range {S : SSet.{0}} (A : S.Subcomplex) (n : ℕ)
    (c : (chains S).X n) :
    c ∈ Set.range ((inclusion A).f n) ↔
      ∀ σ, σ ∉ A.obj (Opposite.op ⦋n⦌) → (coordinates S n).hom c σ = 0 := by
  have hv : Function.Injective (fun σ : simplex A n => σ.val) := Subtype.val_injective
  constructor
  · rintro ⟨b, rfl⟩ σ hσ
    rw [coordinates_map_apply]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hσ)
  · intro h
    have hh : (coordinates S n).hom c ∈
        Set.range (Finsupp.mapDomain (fun σ : simplex A n => σ.val)) :=
      (Finsupp.mem_range_mapDomain_iff (fun σ : simplex A n => σ.val) hv _).mpr (by simpa using h)
    obtain ⟨b, hb⟩ := hh
    refine ⟨(coordinates A n).inv b, ?_⟩
    apply (coordinates S n).toLinearEquiv.injective
    change (coordinates S n).hom _ = (coordinates S n).hom c
    rw [coordinates_map_apply]
    simpa using hb

abbrev imageChain {S : SSet.{0}} (A : S.Subcomplex) (n : ℕ) :
    Submodule ℚ ((chains S).X n) := LinearMap.range ((inclusion A).f n).hom

lemma imageChain_inf {S : SSet.{0}} (A B : S.Subcomplex) (n : ℕ) :
    imageChain (A ⊓ B) n = imageChain A n ⊓ imageChain B n := by
  ext c
  change (c ∈ Set.range ((inclusion (A ⊓ B)).f n)) ↔
    c ∈ Set.range ((inclusion A).f n) ∧ c ∈ Set.range ((inclusion B).f n)
  simp only [mem_inclusion_range]
  constructor
  · intro h
    exact ⟨fun σ hσ => h σ (by exact fun h' => hσ h'.1),
      fun σ hσ => h σ (by exact fun h' => hσ h'.2)⟩
  · rintro ⟨hA, hB⟩ σ hσ
    by_cases ha : σ ∈ A.obj _
    · exact hB σ (by intro hb; exact hσ ⟨ha, hb⟩)
    · exact hA σ ha

abbrev singularSubset (X : TopCat.{0}) (U : Set X) :
    (TopCat.toSSet.obj X).Subcomplex :=
  RelativeSingular.singularImage (TopPair.ofSubset U)

lemma singularSubset_mono (X : TopCat.{0}) {U V : Set X} (h : U ⊆ V) :
    singularSubset X U ≤ singularSubset X V := by
  intro Δ σ hσ
  exact (RelativeSingular.mem_subset_singularImage_iff X V Δ σ).mpr
    (((RelativeSingular.mem_subset_singularImage_iff X U Δ σ).mp hσ).trans h)

lemma singularSubset_inter (X : TopCat.{0}) (U V : Set X) :
    singularSubset X (U ∩ V) = singularSubset X U ⊓ singularSubset X V := by
  ext Δ σ
  change (σ ∈ (singularSubset X (U ∩ V)).obj Δ) ↔
    σ ∈ (singularSubset X U).obj Δ ∧ σ ∈ (singularSubset X V).obj Δ
  exact (RelativeSingular.mem_subset_singularImage_iff X (U ∩ V) Δ σ).trans
    (Set.subset_inter_iff.trans
      (and_congr (RelativeSingular.mem_subset_singularImage_iff X U Δ σ).symm
        (RelativeSingular.mem_subset_singularImage_iff X V Δ σ).symm))

/-- A small simplex lies wholly in one piece; this is not Sing of their topological union. -/
def smallSing {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    (TopCat.toSSet.obj X).Subcomplex := ⨆ i, singularSubset X (U i)

lemma mem_smallSing {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (Δ : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj Δ) :
    σ ∈ (smallSing X U).obj Δ ↔ ∃ i, Set.range (X.toSSetObjEquiv Δ σ) ⊆ U i := by
  simp only [smallSing, Subfunctor.iSup_obj, Set.mem_iUnion]
  exact exists_congr fun i => RelativeSingular.mem_subset_singularImage_iff X (U i) Δ σ

@[simp] lemma smallSing_empty (X : TopCat.{0}) (U : PEmpty → Set X) :
    smallSing X U = ⊥ := by simp [smallSing]

@[simp] lemma smallSing_single (X : TopCat.{0}) (U : Set X) :
    smallSing X (fun _ : Unit => U) = singularSubset X U := by simp [smallSing]

abbrev smallChain {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :=
  chains (smallSing X U)

abbrev smallInclusion {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    smallChain X U ⟶ RelativeSingular.absoluteChain X := inclusion (smallSing X U)

lemma small_support_iff {ι : Type} (X : TopCat.{0}) (U : ι → Set X) (n : ℕ)
    (c : (RelativeSingular.absoluteChain X).X n) :
    c ∈ Set.range ((smallInclusion X U).f n) ↔
      ∀ σ, (coordinates (TopCat.toSSet.obj X) n).hom c σ ≠ 0 →
        ∃ i, Set.range (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) ⊆ U i := by
  change (chains (TopCat.toSSet.obj X)).X n at c
  change c ∈ Set.range ((inclusion (smallSing X U)).f n) ↔ _
  rw [mem_inclusion_range]
  simp only [← mem_smallSing]
  constructor
  · intro h σ hc
    by_contra hs
    exact hc (h σ hs)
  · intro h σ hs
    by_contra hc
    exact hs (h σ hc)

lemma small_refinement {ι κ : Type} (X : TopCat.{0}) (U : ι → Set X) (V : κ → Set X)
    (r : ι → κ) (h : ∀ i, U i ⊆ V (r i)) : smallSing X U ≤ smallSing X V :=
  iSup_le fun i => le_iSup_of_le (r i) (singularSubset_mono X (h i))

def refinementMap {ι κ : Type} (X : TopCat.{0}) (U : ι → Set X) (V : κ → Set X)
    (r : ι → κ) (h : ∀ i, U i ⊆ V (r i)) : smallChain X U ⟶ smallChain X V :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (small_refinement X U V r h)) coefficient


abbrev subMap {S : SSet.{0}} {A B : S.Subcomplex} (h : A ≤ B) : chains A ⟶ chains B :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) coefficient

@[reassoc (attr := simp)] lemma subMap_comp {S : SSet.{0}} {A B C : S.Subcomplex}
    (h : A ≤ B) (h' : B ≤ C) : subMap h ≫ subMap h' = subMap (h.trans h') := by
  change _ = ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj coefficient).map _
  rw [← Functor.map_comp]
  rfl

@[reassoc (attr := simp)] lemma subMap_inclusion {S : SSet.{0}} {A B : S.Subcomplex}
    (h : A ≤ B) : subMap h ≫ inclusion B = inclusion A := by
  change _ = ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj coefficient).map _
  rw [← Functor.map_comp]
  rfl

instance subMap_mono {S : SSet.{0}} {A B : S.Subcomplex} (h : A ≤ B) :
    Mono (subMap h) :=
  inferInstanceAs (Mono (SSet.chainComplexMap
    (SSetPair.of (SSet.Subcomplex.homOfLE h)).hom coefficient))

def subsetImageChainIso (X : TopCat.{0}) (U : Set X) :
    RelativeSingular.absoluteChain (TopCat.of U) ≅ chains (singularSubset X U) :=
  ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj coefficient).mapIso
    (RelativeSingular.singularImageIso (TopPair.ofSubset U))

@[reassoc] lemma subsetImageChainIso_inclusion (X : TopCat.{0}) (U : Set X) :
    (subsetImageChainIso X U).hom ≫ inclusion (singularSubset X U) =
      RelativeSingular.inclusionChain (TopPair.ofSubset U) := by
  dsimp only [subsetImageChainIso, Functor.mapIso_hom, inclusion]
  rw [← Functor.map_comp]
  rfl

/-- The actual postcomposition of a small simplex is small under the stated cover map. -/
lemma smallMap_range {ι : Type} {X Y : TopCat.{0}} (f : X ⟶ Y)
    (U : ι → Set X) (V : ι → Set Y) (h : ∀ i, f '' U i ⊆ V i) :
    SSet.Subcomplex.range ((smallSing X U).ι ≫ TopCat.toSSet.map f) ≤ smallSing Y V := by
  rintro Δ σ ⟨τ, rfl⟩
  obtain ⟨i, hi⟩ := (mem_smallSing X U Δ τ.val).mp τ.property
  apply (mem_smallSing Y V Δ _).mpr
  refine ⟨i, ?_⟩
  rintro y ⟨t, rfl⟩
  exact h i ⟨X.toSSetObjEquiv Δ τ.val t, hi ⟨t, rfl⟩, rfl⟩

def smallMap {ι : Type} {X Y : TopCat.{0}} (f : X ⟶ Y)
    (U : ι → Set X) (V : ι → Set Y) (h : ∀ i, f '' U i ⊆ V i) :
    smallChain X U ⟶ smallChain Y V :=
  SSet.chainComplexMap (SSet.Subcomplex.lift
    ((smallSing X U).ι ≫ TopCat.toSSet.map f) (smallMap_range f U V h)) coefficient

@[reassoc] lemma smallMap_inclusion {ι : Type} {X Y : TopCat.{0}} (f : X ⟶ Y)
    (U : ι → Set X) (V : ι → Set Y) (h : ∀ i, f '' U i ⊆ V i) :
    smallMap f U V h ≫ smallInclusion Y V =
      smallInclusion X U ≫ SSet.chainComplexMap (TopCat.toSSet.map f) coefficient := by
  dsimp only [smallMap, smallInclusion, inclusion]
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl


/-- The empty cover has the actual zero chain complex, in every degree. -/
lemma smallChain_empty_isZero (X : TopCat.{0}) (U : PEmpty → Set X) :
    IsZero (smallChain X U) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro n
  apply (smallSing X U).toSSet.chainComplex_hom_ext
  intro σ
  obtain ⟨i, _⟩ := (mem_smallSing X U (Opposite.op ⦋n⦌) σ.val).mp σ.property
  exact i.elim

end WP.Topology.RationalSingularChains
