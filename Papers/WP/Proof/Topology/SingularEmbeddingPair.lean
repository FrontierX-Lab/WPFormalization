import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.SimplicialSet.SSetPair
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

noncomputable section
open CategoryTheory Simplicial Opposite Convexity

namespace WP.Topology.RelativeSingular

/-- An actual embedding induces a monomorphism of singular simplicial sets. -/
instance singularMap_mono (P : TopPair.{0}) : Mono (TopCat.toSSet.map P.map) := by
  let : Mono P.map := (TopCat.mono_iff_injective _).mpr P.isEmbedding_map.injective
  infer_instance

/-- The genuine singular pair of the original topological embedding. -/
abbrev singularPair (P : TopPair.{0}) : SSetPair.{0} :=
  SSetPair.of (TopCat.toSSet.map P.map)

/-- Commuting squares of actual topological maps induce commuting singular squares. -/
def singularPairMap {P Q : TopPair.{0}} (f : P ⟶ Q) : singularPair P ⟶ singularPair Q :=
  SSetPair.homMk (TopCat.toSSet.map (TopPair.Hom.snd f))
    (TopCat.toSSet.map (TopPair.Hom.fst f)) (by
      change TopCat.toSSet.map (TopPair.Hom.snd f) ≫ TopCat.toSSet.map Q.map =
        TopCat.toSSet.map P.map ≫ TopCat.toSSet.map (TopPair.Hom.fst f)
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, TopPair.Hom.w f])

def singularPairFunctor : TopPair.{0} ⥤ SSetPair.{0} where
  obj := singularPair
  map := singularPairMap
  map_id P := by
    apply MorphismProperty.Arrow.Hom.ext
    · change TopCat.toSSet.map (𝟙 P.snd) = 𝟙 _
      exact TopCat.toSSet.map_id _
    · change TopCat.toSSet.map (𝟙 P.fst) = 𝟙 _
      exact TopCat.toSSet.map_id _
  map_comp f g := by
    apply MorphismProperty.Arrow.Hom.ext
    · change TopCat.toSSet.map (TopPair.Hom.snd f ≫ TopPair.Hom.snd g) =
        TopCat.toSSet.map (TopPair.Hom.snd f) ≫ TopCat.toSSet.map (TopPair.Hom.snd g)
      exact TopCat.toSSet.map_comp _ _
    · change TopCat.toSSet.map (TopPair.Hom.fst f ≫ TopPair.Hom.fst g) =
        TopCat.toSSet.map (TopPair.Hom.fst f) ≫ TopCat.toSSet.map (TopPair.Hom.fst g)
      exact TopCat.toSSet.map_comp _ _

/-- The actual simplicial subcomplex image, in the original singular ambient space. -/
abbrev singularImage (P : TopPair.{0}) : (TopCat.toSSet.obj P.fst).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map P.map)

/-- This is the true image factorization isomorphism, not a cardinality comparison. -/
def singularImageIso (P : TopPair.{0}) :
    TopCat.toSSet.obj P.snd ≅ (singularImage P).toSSet :=
  asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map P.map))

@[reassoc (attr := simp)] theorem singularImageIso_hom_comp (P : TopPair.{0}) :
    (singularImageIso P).hom ≫ (singularImage P).ι = TopCat.toSSet.map P.map := rfl

/-- Direct and image pairs are isomorphic over the identity of the ACTUAL ambient Sing(X). -/
def singularImagePairIso (P : TopPair.{0}) : singularPair P ≅ (singularImage P).pair :=
  MorphismProperty.Arrow.isoMk (singularImageIso P) (Iso.refl _)
    (by
      change SSet.Subcomplex.toRange (TopCat.toSSet.map P.map) ≫
        (singularImage P).ι = TopCat.toSSet.map P.map ≫ 𝟙 _
      simpa only [Category.comp_id] using SSet.Subcomplex.toRange_ι (TopCat.toSSet.map P.map))

/-- Under the actual standard-simplex correspondence, the singular map is postcomposition. -/
theorem singular_map_simplex (P : TopPair.{0}) (n : SimplexCategoryᵒᵖ)
    (τ : (TopCat.toSSet.obj P.snd).obj n) :
    P.fst.toSSetObjEquiv n ((TopCat.toSSet.map P.map).app n τ) =
      P.map.hom.comp (P.snd.toSSetObjEquiv n τ) := rfl

/-- Every image simplex has an actual continuous lift into the embedded space, and conversely. -/
theorem mem_singularImage_iff_lift (P : TopPair.{0}) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj P.fst).obj n) :
    σ ∈ (singularImage P).obj n ↔
      ∃ τ : C(StdSimplex ℝ (Fin (n.unop.len + 1)), P.snd),
        P.map.hom.comp τ = P.fst.toSSetObjEquiv n σ := by
  change (∃ τ, (TopCat.toSSet.map P.map).app n τ = σ) ↔ _
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨P.snd.toSSetObjEquiv n τ, rfl⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨(P.snd.toSSetObjEquiv n).symm τ, ?_⟩
    apply (P.fst.toSSetObjEquiv n).injective
    simpa only [singular_map_simplex, Equiv.apply_symm_apply] using hτ

/-- For a genuine subspace, exactly the singular simplices whose values lie in A occur. -/
theorem mem_subset_singularImage_iff (X : TopCat.{0}) (A : Set X)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (singularImage (TopPair.ofSubset A)).obj n ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ A := by
  constructor
  · intro hs
    obtain ⟨τ, hτ⟩ := (mem_singularImage_iff_lift (TopPair.ofSubset A) n σ).mp hs
    rintro _ ⟨x, rfl⟩
    have h := congrArg (fun f => f x) hτ
    exact h ▸ (τ x).property
  · intro h
    apply (mem_singularImage_iff_lift (TopPair.ofSubset A) n σ).mpr
    let τ : C(StdSimplex ℝ (Fin (n.unop.len + 1)), A) :=
      ⟨fun x => ⟨X.toSSetObjEquiv n σ x, h ⟨x, rfl⟩⟩,
        (X.toSSetObjEquiv n σ).continuous.subtype_mk _⟩
    exact ⟨τ, rfl⟩

end WP.Topology.RelativeSingular
