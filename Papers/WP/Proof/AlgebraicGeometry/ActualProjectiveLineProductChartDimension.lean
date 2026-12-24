import Papers.WP.Proof.AlgebraicGeometry.ActualCurveDimensionCharts
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveCurveDimensionAndPresentation
import Mathlib.RingTheory.PolynomialAlgebra

/-! The actual product of a curve with the original projective line has
literal polynomial charts, and proper closed subsets of these integral
charts have dimension at most one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] specializationOrder

variable {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K))

private abbrev originalChartOpen (x : X) := (X.affineCover.f (X.affineCover.idx x)).opensRange

private theorem originalChart_affine (x : X) : IsAffineOpen (originalChartOpen x) :=
  isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x))

/-- The original chosen affine opens, with their literal structure rings. -/
def actualOriginalSpecChartCover (X : Scheme.{0}) : X.OpenCover :=
  Scheme.Cover.mkOfCovers X (fun x => Spec Γ(X, originalChartOpen x))
    (fun x => (originalChart_affine x).fromSpec)
    (by
      intro x
      refine ⟨x, ?_⟩
      change x ∈ (originalChart_affine x).fromSpec.opensRange
      rw [IsAffineOpen.opensRange_fromSpec]
      exact X.affineCover.covers x)
    (by intro x; infer_instance)

/-- Each of the original chosen affine charts contains its indexing point. -/
theorem actualOriginalSpecChartCover_mem (x : X) :
    x ∈ ((actualOriginalSpecChartCover X).f x).opensRange := by
  change x ∈ (originalChart_affine x).fromSpec.opensRange
  rw [IsAffineOpen.opensRange_fromSpec]
  exact X.affineCover.covers x

/-- The actual product is covered by pairs of original affine charts. -/
def actualProjectiveLineProductCover : (pullback q (lineStructureMorphism K)).OpenCover :=
  Scheme.Pullback.openCoverOfLeftRight
    (actualOriginalSpecChartCover X) (lineTwoChartCover K) q (lineStructureMorphism K)

/-- Each original polynomial chart of the line becomes the literal
polynomial spectrum of the original chart ring after affine base change. -/
def actualProjectiveLineProductPolynomialIso (A : CommRingCat)
    (s : Spec A ⟶ Spec (CommRingCat.of K)) (i : Bool) :
    pullback s (linePolynomialChart K i ≫ lineStructureMorphism K) ≅
      Spec (CommRingCat.of (Polynomial A)) := by
  let r := Spec.preimage s
  let : Algebra K A := r.hom.toAlgebra
  let e := (polyEquivTensor K A).toRingEquiv.toCommRingCatIso
  exact pullback.congrHom (Spec.map_preimage s).symm (linePolynomialChart_ground K i) ≪≫
    pullbackSpecIso K A (Polynomial K) ≪≫ Scheme.Spec.mapIso e.op

/-- An actual nonempty affine chart of an integral curve, multiplied by
one of the original projective line charts, is integral of dimension at most two. -/
theorem actualProjectiveLineProductChart_integral_dimension
    [IsIntegral X] [LocallyOfFiniteType q] (hX : topologicalKrullDim X ≤ 1)
    (A : CommRingCat) (f : Spec A ⟶ X) [IsOpenImmersion f] [Nonempty ↥(Spec A)] (i : Bool) :
    let Z := pullback (f ≫ q) (linePolynomialChart K i ≫ lineStructureMorphism K)
    IsIntegral Z ∧ topologicalKrullDim Z ≤ 2 := by
  let : IsIntegral (Spec A) := isIntegral_of_isOpenImmersion f
  let : IsDomain A := (affine_isIntegral_iff A).mp inferInstance
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : IsLocallyNoetherian (Spec A) := isLocallyNoetherian_of_isOpenImmersion f
  let : IsNoetherianRing A := isLocallyNoetherian_Spec.mp inferInstance
  let e := actualProjectiveLineProductPolynomialIso A (f ≫ q) i
  refine ⟨IsIntegral.of_isIso e.inv, ?_⟩
  have hA : ringKrullDim A ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hX
  rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (Polynomial A)) ≤ 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing]
  calc
    ringKrullDim A + 1 ≤ 1 + 1 := add_le_add hA (le_refl 1)
    _ = 2 := by norm_num

/-- A proper closed subscheme of an integral scheme of dimension at most
two has dimension at most one. -/
theorem actualClosedProperSubscheme_dimensionLeOne {Y Z : Scheme.{0}}
    [IsIntegral Z] (i : Y ⟶ Z) [IsClosedImmersion i]
    (hDim : topologicalKrullDim Z ≤ 2) (hProper : Set.range i ≠ Set.univ) :
    topologicalKrullDim Y ≤ 1 := by
  apply (WP.AlgebraicGeometry.actualScheme_dimensionLeOne_iff_specializations Y).mpr
  intro x y z hyx hzy
  by_contra! hxy
  let g := genericPoint Z
  have hgn : g ∉ Set.range i := by
    intro hg
    apply hProper
    exact Set.eq_univ_of_univ_subset (by
      rw [← genericPoint_closure Z]
      exact closure_minimal (Set.singleton_subset_iff.mpr hg) i.isClosedEmbedding.isClosed_range)
  have h₁ : i x < i y := lt_of_le_of_ne (hyx.map i.continuous)
    (fun h => hxy.1 (i.isClosedEmbedding.injective h))
  have h₂ : i y < i z := lt_of_le_of_ne (hzy.map i.continuous)
    (fun h => hxy.2 (i.isClosedEmbedding.injective h))
  have h₃ : i z < g := lt_of_le_of_ne (genericPoint_specializes (i z))
    (fun h => hgn ⟨z, h⟩)
  let s₀ : LTSeries Z := RelSeries.singleton _ (i x)
  let s₁ := s₀.snoc (i y) (by simpa [s₀] using h₁)
  let s₂ := s₁.snoc (i z) (by simpa [s₁] using h₂)
  let s := s₂.snoc g (by simpa [s₂] using h₃)
  have hk : Order.krullDim Z ≤ 2 := (sober_dimension_eq_order (X := Z)) ▸ hDim
  have h := (LTSeries.length_le_krullDim s).trans hk
  norm_num [s, s₂, s₁, s₀] at h

end WP.AlgebraicGeometry.MarkedCurves
