import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkExclusiveAffineCover
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechPositiveMap
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionMarkedMorphismLift

/-! The actual positive Cartier line has exact positive cochains whenever
the original structure sheaf has exact positive cochains on the chosen cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.AffineH1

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
private abbrev O := (affineGroundModuleSheafFunctor (q F)).obj (unit (X F))
private abbrev L := (affineGroundModuleSheafFunctor (q F)).obj (M F)

set_option maxHeartbeats 1800000 in
-- The special cover identifies the two coefficients in all positive ordered degrees.
/-- Exact positive ordered cochains of the original structure sheaf
suffice to lift every actual closed-fibre section of the third marked line. -/
theorem actualTrinionPositiveDivisorSection_surjective_of_structurePositiveExact
    (hO : ∀ (m : ℕ) (U : Fin m → (X F).Opens), iSup U = ⊤ →
      (∀ i, IsAffineOpen (U i)) →
      actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex (O F) U)) :
    Function.Surjective (actualGroundPullbackSection (q F) (p F) (f F) (H F).w
      (M F) (N F) (e F) ⊤) := by
  obtain ⟨m,U,hU,hAff,hFrames,hOff⟩ := exists_actualSingleMarkDivisor_exclusiveAffineFrames (A F) 2
  let : IsProper (q F) := (A F).prestable.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let : (M F).IsLocallyFree := actualSingleMarkDivisorLine_locallyFree_over_any_base (A F) 2
  let C := actualFiniteOrderedCechComplex (L F) U
  let t := (affineGroundModuleSheafFunctor (q F)).map (actualSingleMarkDivisorSection (A F) 2)
  have hL : actualOrderedCechPositiveExact C := by
    apply actualOrderedCechPositiveExact_of_positiveBijective t U _ (hO m U hU hAff)
    intro n s
    let i : Fin (n + 2) := 0
    let j : Fin (n + 2) := ⟨1,by omega⟩
    have hij : s.val i ≠ s.val j := by
      intro h
      have hv := congrArg Fin.val (s.property.injective h)
      change 0 = 1 at hv
      omega
    let V := ⨅ a, U (s.val a)
    have hV : V ≤ U (s.val i) ⊓ U (s.val j) := le_inf
      (iInf_le (fun a => U (s.val a)) i) (iInf_le (fun a => U (s.val a)) j)
    exact actualSingleMarkDivisorSection_sections_bijective_off_mark (A F) 2 V
      ((hOff _ _ hij).mono_left hV)
  have hFlat (n : ℕ) : Module.Flat R (C.X n) := by
    apply actualFiniteOrderedCechComplex_flat
    intro s _
    exact actualSingleMarkDivisor_framedSubopenSections_flat (A F) 2
      (iInf_le (fun i => U (s i)) 0) (IsAffineOpen.iInf (fun i => hAff (s i))) (hFrames (s 0)).some
  have hFinite (n : ℕ) : Module.Finite R
      ((LinearMap.ker ((C.d (n + 1) (n + 2)).hom)) ⧸
        LinearMap.range (actualCechDifferentialToCycles C n)) := by
    let d := actualCechDifferentialToCycles C n
    let Q := (LinearMap.ker ((C.d (n + 1) (n + 2)).hom)) ⧸ LinearMap.range d
    have hSurj : Function.Surjective d := by
      intro z
      obtain ⟨w,hw⟩ := (hL n z.val).mp z.property
      exact ⟨w,Subtype.ext hw⟩
    have hRange := LinearMap.range_eq_top.mpr hSurj
    have hZero (z : Q) : z = 0 := by
      obtain ⟨w,rfl⟩ := (LinearMap.range d).mkQ_surjective z
      change (Submodule.Quotient.mk w : Q) = 0
      rw [Submodule.Quotient.mk_eq_zero, hRange]
      trivial
    have hQ : Subsingleton Q := ⟨fun x y => (hZero x).trans (hZero y).symm⟩
    exact Module.Finite.of_surjective (0 : R →ₗ[R] Q) (fun z => ⟨0,hQ.elim _ _⟩)
  exact actualSingleMarkDivisorSection_surjective_of_affineOrderedCech (A F) 2 U
    hU hAff hFlat hFinite
    (actualGenusZeroTrinionFibre_orderedCech_positiveExact F (k (R := R)) (y (R := R))
      (fun i => f F ⁻¹ᵁ U i))

end WP.AlgebraicGeometry.MarkedCurves
