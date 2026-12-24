import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionMarkedMorphismLift
import Mathlib.RingTheory.HopkinsLevitzki

/-! Construct the whole original marked relative morphism over a local
base with nilpotent maximal ideal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev k := IsLocalRing.ResidueField R
private abbrev y := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev B := cartesianStableFamily (A F) (y (R := R))
private abbrev X := (A F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev p := (B F).prestable.projection
private abbrev f := pullback.fst (q F) (y (R := R))
private abbrev H := IsPullback.of_hasPullback (q F) (y (R := R))
private abbrev M := actualSingleMarkDivisorLine (A F) 2
private abbrev N := actualSingleMarkDivisorLine (B F) 2
private abbrev e := (actualSingleMarkDivisorLine_baseChangeIso (A F) (y (R := R)) 2).hom

set_option maxHeartbeats 1700000 in
-- The finite framed cover is built on the actual original scheme.
/-- A local base with nilpotent maximal ideal has the genuine original
three-marked relative projective-line morphism. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_of_nilpotentMaximalIdeal
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (K : Type) [Field K] (ρ : Polynomial K →+* R) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      ∀ i, (A F).prestable.marks i ≫ a = originalRelativeMark K (basePoint K R ρ) i := by
  obtain ⟨m,U,hU,hAff,hFrames⟩ := exists_actualSingleMarkDivisor_finiteAffineFrames (A F) 2
  refine exists_actualTrinion_markedRelativeLineMorphism_of_finitePositiveCech F U K ρ
    hU hAff hFrames ?_
  let : IsProper (q F) := (A F).prestable.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let : (M F).IsLocallyFree := actualSingleMarkDivisorLine_locallyFree_over_any_base (A F) 2
  let G := (affineGroundModuleSheafFunctor (q F)).obj (M F)
  let C := actualFiniteOrderedCechComplex G U
  let V (i : Fin m) := f F ⁻¹ᵁ U i
  let D := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (p F)).obj (N F)) V
  let u (j : ℕ) := actualGroundPullbackOrderedCechTensor (q F) (p F) (f F) (H F).w
    (M F) (N F) (e F) U j
  have hFlat (n : ℕ) : Module.Flat R (C.X n) := by
    apply actualFiniteOrderedCechComplex_flat
    intro s _
    exact actualSingleMarkDivisor_framedSubopenSections_flat (A F) 2
      (iInf_le (fun i => U (s i)) 0) (IsAffineOpen.iInf (fun i => hAff (s i))) (hFrames (s 0)).some
  have hBij (j : ℕ) : Function.Bijective (u j) := by
    apply actualGroundPullbackOrderedCechTensor_bijective
    intro s
    apply actualGroundPullbackSectionTensor_bijective_of_affine (H F) (M F) (N F) (e F)
    exact IsAffineOpen.iInf (fun i => hAff (s.val i))
  have hPos : actualOrderedCechPositiveExact D :=
    actualGenusZeroTrinionFibre_orderedCech_positiveExact F (k (R := R)) (y (R := R)) V
  let d (j : ℕ) := ((C.d j (j + 1)).hom).lTensor (k (R := R))
  have hComm (j : ℕ) (x) : u (j + 1) (d j x) = D.d j (j + 1) (u j x) :=
    actualGroundPullbackOrderedCechTensor_differential (q F) (p F) (f F) (H F).w
      (M F) (N F) (e F) U j x
  have hExact (j : ℕ) : Function.Exact (d j) (d (j + 1)) := by
    intro x
    constructor
    · intro hz
      have h' : D.d (j + 1) (j + 2) (u (j + 1) x) = 0 := by
        rw [← hComm, hz, map_zero]
      obtain ⟨w,hw⟩ := (hPos j (u (j + 1) x)).mp h'
      obtain ⟨z,hz'⟩ := (hBij j).surjective w
      exact ⟨z, (hBij (j + 1)).injective ((hComm j z).trans (hz' ▸ hw))⟩
    · rintro ⟨z,rfl⟩
      apply (hBij (j + 2)).injective
      rw [hComm, hComm, map_zero]
      exact (hPos j _).mpr ⟨u j z,rfl⟩
  intro n
  let Q := (LinearMap.ker ((C.d (n + 1) (n + 2)).hom)) ⧸
    LinearMap.range (actualCechDifferentialToCycles C n)
  have hQ : Subsingleton Q :=
    actualBoundedCech_positiveCohomology_subsingleton_of_nilpotent C hNil m
      (actualFiniteOrderedCechComplex_bounded G U) hFlat hExact n
  exact Module.Finite.of_surjective (0 : R →ₗ[R] Q) (fun z => ⟨0,hQ.elim _ _⟩)

/-- Over every actual Artinian local ring the original trinion has its
whole genuine three-marked relative projective-line morphism. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_of_artinian
    [IsArtinianRing R] (K : Type) [Field K] (ρ : Polynomial K →+* R) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      ∀ i, (A F).prestable.marks i ≫ a = originalRelativeMark K (basePoint K R ρ) i :=
  exists_actualTrinion_markedRelativeLineMorphism_of_nilpotentMaximalIdeal F
    ((isArtinianRing_iff_isNilpotent_maximalIdeal R).mp inferInstance) K ρ

end WP.AlgebraicGeometry.MarkedCurves
