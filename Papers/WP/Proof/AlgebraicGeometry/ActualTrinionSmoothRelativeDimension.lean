import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionSmoothFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalFieldDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualScalarPullback
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The exact relative dimension of the original trinion is one on the
whole original base, as witnessed by the literal classified fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The overlapping actual polynomial charts of the original projective
line have standard smooth relative dimension one. -/
theorem originalProjectiveLine_smoothOfRelativeDimensionOne (K : Type) [Field K] :
    SmoothOfRelativeDimension 1 (lineStructureMorphism K) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover
    (P := @SmoothOfRelativeDimension 1) (lineTwoChartCover K)]
  intro b
  change SmoothOfRelativeDimension 1 (linePolynomialChart K b ≫ lineStructureMorphism K)
  rw [linePolynomialChart_ground]
  have h : Algebra.IsStandardSmoothOfRelativeDimension 1 K (Polynomial K) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      (MvPolynomial.uniqueAlgEquiv K (Fin 1))
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr h)

/-- A smooth morphism admits actual source neighbourhoods with a fixed
standard smooth relative dimension. -/
theorem actualSmooth_exists_fixedRelativeDimensionNeighbourhood {X S : Scheme.{0}}
    (g : X ⟶ S) [Smooth g] (x : X) :
    ∃ (U : X.Opens) (d : ℕ), x ∈ U ∧ SmoothOfRelativeDimension d (U.ι ≫ g) := by
  obtain ⟨V, hV, U, hU, hx, hUV, hStd⟩ := Smooth.exists_isStandardSmooth g x
  let f := (g.appLE V U hUV).hom
  let : Algebra Γ(S, V) Γ(X, U) := f.toAlgebra
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hStd.toAlgebra.out
  let d := P.dimension
  have hStdD : RingHom.IsStandardSmoothOfRelativeDimension d f :=
    P.isStandardSmoothOfRelativeDimension rfl
  let gUV := g.resLE V U hUV
  have _ : IsAffine V.toScheme := hV
  have _ : IsAffine U.toScheme := hU
  have _ : SmoothOfRelativeDimension d gUV := by
    apply (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension d)).mpr
    exact ((RingHom.locally_respectsIso
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso).arrow_mk_iso_iff
        (arrowResLEAppIso g V U hUV)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso f hStdD)
  refine ⟨U, d, hx, ?_⟩
  rw [← g.resLE_comp_ι hUV]
  exact add_zero d ▸ (inferInstanceAs (SmoothOfRelativeDimension (d + 0) (gUV ≫ V.ι)))

/-- A smooth morphism whose literal residue fibres have fixed relative
dimension has that dimension everywhere on the original source. -/
theorem actualSmoothRelativeDimension_of_residueFibres {X S : Scheme.{0}}
    (g : X ⟶ S) [Smooth g] (d : ℕ)
    (h : ∀ z : S, SmoothOfRelativeDimension d (pullback.fst (S.fromSpecResidueField z) g)) :
    SmoothOfRelativeDimension d g := by
  classical
  choose U n hx hU using actualSmooth_exists_fixedRelativeDimensionNeighbourhood g
  have hCover : ⨆ x, U x = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top U (P := @SmoothOfRelativeDimension d) hCover).mpr
  intro x
  let r := S.fromSpecResidueField (g x)
  let p := (U x).ι ≫ g
  let j := actualScalarChartMap r g p (U x).ι rfl
  have _ : SmoothOfRelativeDimension (n x) p := hU x
  have hN : SmoothOfRelativeDimension (n x) (pullback.fst r p) :=
    MorphismProperty.pullback_fst _ _ (hU x)
  have _ : IsOpenImmersion j := MorphismProperty.of_isPullback
    (actualScalarChartMap_isPullback r g p (U x).ι rfl).flip inferInstance
  have _ : SmoothOfRelativeDimension d (pullback.fst r g) := h (g x)
  have hD : SmoothOfRelativeDimension d (pullback.fst r p) := by
    rw [← actualScalarChartMap_fst r g p (U x).ι rfl]
    exact zero_add d ▸ (inferInstanceAs (SmoothOfRelativeDimension (0 + d) (j ≫ pullback.fst r g)))
  let z := IsLocalRing.closedPoint (S.residueField (g x))
  have hz : r z = p ⟨x, hx x⟩ := by
    rw [Scheme.fromSpecResidueField_apply, Scheme.Hom.comp_apply]
    rfl
  obtain ⟨a, _, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback r p)
    z ⟨x, hx x⟩ hz
  have hEq := WP.Geometry.Prestable.smoothRelativeDimension_eq_of_nonempty
    (pullback.fst r p) a (n x) d hN hD
  exact hEq ▸ hU x

/-- The original stable trinion is smooth of relative dimension one over
its entire original complex base. -/
theorem actualStableTrinionFamily_smoothOfRelativeDimensionOne {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 3) :
    SmoothOfRelativeDimension 1 F.prestable.projection := by
  have _ : Smooth F.prestable.projection := actualStableTrinionFamily_smooth y F
  apply actualSmoothRelativeDimension_of_residueFibres _ 1
  intro x
  let K := S.residueField x
  let z := S.fromSpecResidueField x
  let a := (actualStableTrinionFibre_markedIso_unique y F K z).default
  have _ : SmoothOfRelativeDimension 1 (lineStructureMorphism K) :=
    originalProjectiveLine_smoothOfRelativeDimensionOne K
  rw [← pullbackSymmetry_hom_comp_snd z F.prestable.projection, ← a.hom_over]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 1))
    ((pullbackSymmetry z F.prestable.projection).hom ≫ a.iso.hom ≫ lineStructureMorphism K))

end WP.AlgebraicGeometry.MarkedCurves
