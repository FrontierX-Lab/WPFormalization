import Papers.WP.Proof.AlgebraicGeometry.ActualStableExpansionChartAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRepresentativeChartComparison

/-! Universal marked charts and their double overlaps without separation of the bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {ι : Type}

variable (h : 2 < 2 * g) (Y : ι → M g 0)
  [∀ i, LocallyOfFiniteType (Y i).ground]

/-- Expanding the diagonal preserves an étale atlas. No smoothness
restriction is imposed on either stable family or on the retained point. -/
theorem chartAtlas_forgetPointRepresentative (hy : chartAtlas Y) :
    chartAtlas (fun i => (forgetPointRepresentativeFunctor h).obj (Y i)) := by
  intro X
  obtain ⟨P, C, hc, ht, hs⟩ := hy ((forgetPoint h).obj X)
  choose Q E he hf using fun i => forgetPointRepresentative_span h X (Y i)
  let _ (i : ι) : IsLocallyNoetherian (P i) := LocallyOfFiniteType.isLocallyNoetherian (C i).left
  let _ (i : ι) : IsLocallyNoetherian (Q i) := LocallyOfFiniteType.isLocallyNoetherian (E i).left
  choose f hl hr using fun i =>
    forgetPointRepresentative_span_iso h X (Y i) (C i) (E i) (hc i) (he i)
  refine ⟨Q, E, he, ?_, ?_⟩
  · intro i
    have hE : (E i).left = (f i).inv ≫ (C i).left := by
      rw [← hl i, Iso.inv_hom_id_assoc]
    rw [hE]
    infer_instance
  · intro x
    obtain ⟨i, z, hz⟩ := hs x
    refine ⟨i, (f i).hom z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hl]
    exact hz

open WP.Geometry.Prestable

private abbrev D (A : M g 0) := (forgetPointRepresentativeFunctor h).obj A

/-- Both sides of the comparison scheme of the marked charts are pullbacks
of the actual curves. The resulting projection to the unmarked comparison
scheme is a proper flat family of connected reduced nodal curves of genus g. -/
theorem forgetPointRepresentative_doubleSpan_geometry (A B : M g 0)
    {P Q : Scheme.{0}} [IsLocallyNoetherian P] [IsLocallyNoetherian Q]
    (C : MarkedChartSpan A.ground B.ground A.family B.family P)
    (E : MarkedChartSpan (D h A).ground (D h B).ground (D h A).family (D h B).family Q)
    (hc : C.Universal) (he : E.Universal) :
    ∃ q : Q ⟶ P, IsPullback E.left q A.family.prestable.projection C.left ∧
      IsPullback E.right q B.family.prestable.projection C.right ∧
      IsProper q ∧ Flat q ∧ LocallyOfFinitePresentation q ∧ GeometricallyConnected q ∧
      GeometricallyReduced q ∧ (∀ y : P, topologicalKrullDim ↥(q.fiber y) = 1) ∧
      ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ P),
        PrestableFieldFibre (pullback.snd q y) g := by
  obtain ⟨q,H,G⟩ := forgetPointRepresentative_doubleSpan h A B C E hc he
  have hf (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ P) :
      PrestableFieldFibre (pullback.snd q y) g := by
    have L := (IsPullback.of_hasPullback q y).paste_horiz H
    exact prestableFieldFibre_of_iso (A.family.prestable.geometricFibres K (y ≫ C.left))
      L.isoPullback L.isoPullback_hom_snd
  exact ⟨q,H,G,MorphismProperty.of_isPullback (P := @IsProper) H A.family.prestable.proper,
    MorphismProperty.of_isPullback (P := @Flat) H A.family.prestable.flat,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) H A.family.prestable.lfp,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) H A.family.prestable.connected,
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) H A.family.prestable.reduced,
    fun y => (hf _ (P.fromSpecResidueField y)).dimension,hf⟩

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
