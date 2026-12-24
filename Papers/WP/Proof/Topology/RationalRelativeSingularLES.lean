import Papers.WP.Proof.Topology.SingularEmbeddingPair
import Math.Topology.RationalHomologyHomotopyEquiv
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace WP.Topology.RelativeSingular

abbrev coefficient : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

abbrev absoluteChain (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).obj X

abbrev inclusionChain (P : TopPair.{0}) : absoluteChain P.snd ⟶ absoluteChain P.fst :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).map P.map

/-- The relative chains are Mathlib's actual cokernel construction on the singular inclusion. -/
abbrev chain (P : TopPair.{0}) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularPair P).chainComplex coefficient

abbrev chainπ (P : TopPair.{0}) : absoluteChain P.fst ⟶ chain P :=
  (singularPair P).chainComplexπ coefficient

@[reassoc (attr := simp)] theorem inclusionChain_comp_chainπ (P : TopPair.{0}) :
    inclusionChain P ≫ chainπ P = 0 := (singularPair P).chainComplex_condition coefficient

/-- The original absolute chain complexes and literal induced inclusion form the cokernel. -/
def chainIsCokernel (P : TopPair.{0}) :
    IsColimit (CokernelCofork.ofπ (chainπ P) (inclusionChain_comp_chainπ P)) :=
  (singularPair P).isColimitCokernelCoforkChainComplex coefficient

def chainCokernelIso (P : TopPair.{0}) : cokernel (inclusionChain P) ≅ chain P :=
  (cokernelIsCokernel (inclusionChain P)).coconePointUniqueUpToIso (chainIsCokernel P)

@[reassoc (attr := simp)] theorem chainCokernelIso_π (P : TopPair.{0}) :
    cokernel.π (inclusionChain P) ≫ (chainCokernelIso P).hom = chainπ P := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (inclusionChain P)) (chainIsCokernel P) WalkingParallelPair.one

def chainDegreeIsCokernel (P : TopPair.{0}) (n : ℕ) :
    IsColimit (CokernelCofork.ofπ ((chainπ P).f n)
      (show (inclusionChain P).f n ≫ (chainπ P).f n = 0 from
        (singularPair P).chainComplex_condition_f coefficient n)) :=
  (singularPair P).isColimitCokernelCoforkChainComplexX coefficient n

abbrev chainShortComplex (P : TopPair.{0}) : ShortComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ) :=
  ShortComplex.mk (inclusionChain P) (chainπ P) (inclusionChain_comp_chainπ P)

theorem chain_shortExact (P : TopPair.{0}) : (chainShortComplex P).ShortExact :=
  (singularPair P).shortExact_chainComplexShortComplex coefficient

abbrev chainMap {P Q : TopPair.{0}} (f : P ⟶ Q) : chain P ⟶ chain Q :=
  SSetPair.chainComplexMap (singularPairMap f) coefficient

@[reassoc] theorem chainπ_naturality {P Q : TopPair.{0}} (f : P ⟶ Q) :
    ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).map
        (TopPair.Hom.fst f) ≫ chainπ Q = chainπ P ≫ chainMap f :=
  ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℚ)).app coefficient).naturality
    (singularPairMap f)

/-- The actual short exact sequences form a commuting diagram on genuine pair maps. -/
def chainShortMap {P Q : TopPair.{0}} (f : P ⟶ Q) :
    chainShortComplex P ⟶ chainShortComplex Q where
  τ₁ := ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).map
    (TopPair.Hom.snd f)
  τ₂ := ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).map
    (TopPair.Hom.fst f)
  τ₃ := chainMap f
  comm₁₂ := by
    change ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).map
        (TopPair.Hom.snd f) ≫ inclusionChain Q = inclusionChain P ≫ _
    change _ ≫ ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).map Q.map =
      ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).map P.map ≫ _
    rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w f]
  comm₂₃ := chainπ_naturality f

/-- These relative homology groups belong to the actual singular cokernel complex. -/
abbrev group (P : TopPair.{0}) (n : ℕ) : ModuleCat.{0} ℚ :=
  (singularPair P).homology coefficient n

abbrev inclusionMap (P : TopPair.{0}) (n : ℕ) :
    RationalHomology.group P.snd n ⟶ RationalHomology.group P.fst n :=
  RationalHomology.map P.map.hom n

abbrev π (P : TopPair.{0}) (n : ℕ) : RationalHomology.group P.fst n ⟶ group P n :=
  (singularPair P).homologyπ coefficient n

abbrev δ (P : TopPair.{0}) (m : ℕ) : group P (m + 1) ⟶ RationalHomology.group P.snd m :=
  (singularPair P).homologyδ coefficient (m + 1) m rfl

abbrev map {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) : group P n ⟶ group Q n :=
  SSetPair.homologyMap (singularPairMap f) coefficient n

@[simp] theorem map_id (P : TopPair.{0}) (n : ℕ) : map (𝟙 P) n = 𝟙 (group P n) := by
  change ((SSetPair.homologyFunctor coefficient n).map
    (singularPairFunctor.map (𝟙 P))) = _
  rw [singularPairFunctor.map_id, (SSetPair.homologyFunctor coefficient n).map_id]
  rfl

@[reassoc] theorem map_comp {P Q T : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ T) (n : ℕ) :
    map (f ≫ g) n = map f n ≫ map g n := by
  change (SSetPair.homologyFunctor coefficient n).map (singularPairFunctor.map (f ≫ g)) = _
  rw [singularPairFunctor.map_comp, (SSetPair.homologyFunctor coefficient n).map_comp]
  rfl

@[reassoc (attr := simp)] theorem inclusionMap_comp_π (P : TopPair.{0}) (n : ℕ) :
    inclusionMap P n ≫ π P n = 0 :=
  (singularPair P).homologyMap_hom_homologyπ coefficient n

@[reassoc (attr := simp)] theorem π_comp_δ (P : TopPair.{0}) (m : ℕ) :
    π P (m + 1) ≫ δ P m = 0 :=
  (singularPair P).comp_homologyδ coefficient (m + 1) m rfl

@[reassoc (attr := simp)] theorem δ_comp_inclusionMap (P : TopPair.{0}) (m : ℕ) :
    δ P m ≫ inclusionMap P m = 0 :=
  (singularPair P).homologyδ_comp coefficient (m + 1) m rfl

@[reassoc] theorem π_naturality {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) :
    RationalHomology.map (TopPair.Hom.fst f).hom n ≫ π Q n = π P n ≫ map f n := by
  change HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).map
        (TopPair.Hom.fst f)) n ≫ HomologicalComplex.homologyMap (chainπ Q) n =
    HomologicalComplex.homologyMap (chainπ P) n ≫ HomologicalComplex.homologyMap (chainMap f) n
  have h := congrArg (fun u : absoluteChain P.fst ⟶ chain Q =>
    HomologicalComplex.homologyMap u n) (chainπ_naturality f)
  simpa only [HomologicalComplex.homologyMap_comp] using h

@[reassoc] theorem δ_naturality {P Q : TopPair.{0}} (f : P ⟶ Q) (m : ℕ) :
    δ P m ≫ RationalHomology.map (TopPair.Hom.snd f).hom m = map f (m + 1) ≫ δ Q m :=
  HomologicalComplex.HomologySequence.δ_naturality (chainShortMap f)
    (chain_shortExact P) (chain_shortExact Q) (m + 1) m rfl

/-- Exactness at the ACTUAL H_m(A), including the actual inclusion map. -/
theorem exact_at_subspace (P : TopPair.{0}) (m : ℕ) :
    (ShortComplex.mk (δ P m) (inclusionMap P m) (δ_comp_inclusionMap P m)).Exact :=
  (singularPair P).homology_exact₁ coefficient (m + 1) m rfl

/-- Exactness at the ACTUAL H_n(X). -/
theorem exact_at_ambient (P : TopPair.{0}) (n : ℕ) :
    (ShortComplex.mk (inclusionMap P n) (π P n) (inclusionMap_comp_π P n)).Exact :=
  (singularPair P).homology_exact₂ coefficient n

/-- Exactness at the ACTUAL H_(m+1)(X,A). -/
theorem exact_at_relative (P : TopPair.{0}) (m : ℕ) :
    (ShortComplex.mk (π P (m + 1)) (δ P m) (π_comp_δ P m)).Exact :=
  (singularPair P).homology_exact₃ coefficient (m + 1) m rfl

instance π_zero_epi (P : TopPair.{0}) : Epi (π P 0) :=
  inferInstanceAs (Epi ((singularPair P).homologyπ coefficient 0))

/-- The direct relative construction is genuinely isomorphic to the image-subcomplex version. -/
def imageChainIso (P : TopPair.{0}) :
    chain P ≅ (singularImage P).pair.chainComplex coefficient :=
  ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficient).mapIso
    (singularImagePairIso P)

def imageHomologyIso (P : TopPair.{0}) (n : ℕ) :
    group P n ≅ (singularImage P).pair.homology coefficient n :=
  (SSetPair.homologyFunctor coefficient n).mapIso (singularImagePairIso P)

end WP.Topology.RelativeSingular
