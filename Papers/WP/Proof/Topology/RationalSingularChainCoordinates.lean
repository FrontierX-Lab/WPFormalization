import Papers.WP.Proof.Topology.RationalRelativeSingularLES
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Adjunctions

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

namespace WP.Topology.RationalSingularChains

abbrev coefficient := RelativeSingular.coefficient

abbrev chains (S : SSet.{0}) := S.chainComplex coefficient

abbrev simplex (S : SSet.{0}) (n : ℕ) := S _⦋n⦌

/-- Coordinates on the original coproduct chain object, not a second homology theory. -/
def coordinates (S : SSet.{0}) (n : ℕ) :
    (chains S).X n ≅ ModuleCat.of ℚ (simplex S n →₀ ℚ) :=
  (S.isColimitChainComplexXCofan coefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (simplex S n))

@[reassoc] lemma ι_coordinates (S : SSet.{0}) {n : ℕ} (σ : simplex S n) :
    S.ιChainComplex σ ≫ (coordinates S n).hom =
      ModuleCat.ofHom (Finsupp.lsingle σ) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan coefficient n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (simplex S n)) ⟨σ⟩

/-- The actual coefficient-one chain generator. -/
def generator (S : SSet.{0}) {n : ℕ} (σ : simplex S n) : (chains S).X n :=
  S.ιChainComplex (R := coefficient) σ 1

@[simp] lemma coordinates_generator (S : SSet.{0}) {n : ℕ} (σ : simplex S n) :
    (coordinates S n).hom (generator S σ) = Finsupp.single σ 1 := by
  exact congrArg (fun f : coefficient ⟶ ModuleCat.of ℚ (simplex S n →₀ ℚ) => f 1)
    (ι_coordinates S σ)

lemma coordinates_map {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) :
    (SSet.chainComplexMap f coefficient).f n ≫ (coordinates T n).hom =
      (coordinates S n).hom ≫
        ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (f.app _)) := by
  apply S.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_coordinates,
    ← Category.assoc, ι_coordinates]
  ext q
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma coordinates_map_apply {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
    (c : (chains S).X n) :
    (coordinates T n).hom ((SSet.chainComplexMap f coefficient).f n c) =
      Finsupp.mapDomain (f.app _) ((coordinates S n).hom c) :=
  congrArg (fun h : (chains S).X n ⟶ ModuleCat.of ℚ (simplex T n →₀ ℚ) => h c)
    (coordinates_map f n)

@[simp] lemma map_generator {S T : SSet.{0}} (f : S ⟶ T) {n : ℕ}
    (σ : simplex S n) :
    (SSet.chainComplexMap f coefficient).f n (generator S σ) =
      generator T (f.app _ σ) := by
  exact congrArg (fun h : coefficient ⟶ (chains T).X n => h 1)
    (SSet.ι_chainComplexMap_f S T f coefficient σ)

/-- The boundary is the original alternating face sum, in every degree. -/
lemma boundary_generator (S : SSet.{0}) {n : ℕ} (σ : simplex S (n + 1)) :
    (chains S).d (n + 1) n (generator S σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • generator S (S.δ i σ) := by
  have h := congrArg (fun f : coefficient ⟶ (chains S).X n => f 1)
    (SSet.ιChainComplex_d (R := coefficient) S σ)
  change ((S.ιChainComplex σ ≫ (chains S).d (n + 1) n).hom) 1 =
    ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      S.ιChainComplex (R := coefficient) (S.δ i σ)).hom) 1 at h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply, generator] using h

lemma boundary_zero (S : SSet.{0}) :
    (chains S).d 0 0 = 0 := HomologicalComplex.shape _ _ _ (by simp)

/-- Actual finite support of a chain in the original chain object. -/
def support (S : SSet.{0}) (n : ℕ) (c : (chains S).X n) : Finset (simplex S n) :=
  ((coordinates S n).hom c).support

/-- The whole original singular chain complex, with literal original coordinates. -/
abbrev singularCoordinates (X : TopCat.{0}) (n : ℕ) :
    (RelativeSingular.absoluteChain X).X n ≅
      ModuleCat.of ℚ ((TopCat.toSSet.obj X) _⦋n⦌ →₀ ℚ) :=
  coordinates (TopCat.toSSet.obj X) n

end WP.Topology.RationalSingularChains
