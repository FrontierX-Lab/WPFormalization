import Papers.WP.Proof.AlgebraicGeometry.ActualStablePrimeLogarithmicComparisonsFromOriginal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBaseProjFiniteRelative

/-! Eventual native H¹ vanishing on the actual closed logarithmic power
of a local stable family in characteristic zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem actualComponentList {K : Type} [Field K] {g n : ℕ}
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n) :
    ∃ m : ℕ, Nonempty (Fin (m + 1) ≃ IrreducibleComponent G.prestable.curve) := by
  let q := G.prestable.projection
  let X := G.prestable.curve
  let : IsProper q := G.prestable.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : GeometricallyConnected q := G.prestable.connected
  let : Surjective q := inferInstance
  obtain ⟨x, _⟩ := q.surjective (IsLocalRing.closedPoint K)
  let C := IrreducibleComponent X
  let : Finite C := (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
  let : Nonempty C :=
    ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let : Fintype C := Fintype.ofFinite C
  have hCard : 0 < Fintype.card C := Fintype.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hCard)
  exact ⟨m, ⟨(finCongr hm.symm).trans (Fintype.equivFin C).symm⟩⟩


private abbrev coeff {X : Scheme.{0}} {M : X.Modules} {ι : Type} (U : ι → X.Opens)
    (G : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (i j : ι) : Γ(X, U i ⊓ U j) := actualOpenFrameTransition U G i j

section Change

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
  (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev q := F.prestable.projection
private abbrev f := pullback.fst (q F) b
private abbrev V (i : Fin A.size) := f F b ⁻¹ᵁ O F A i

/-- Actual logarithmic frames inherited along an arbitrary affine ground change. -/
def actualStableLogarithmicFramesOfBaseChange :
    ActualStableLogarithmicFiniteFramesArbitraryBase (cartesianStableFamily F b) where
  size := A.size
  opens i := ⟨V F A b i, by
    let : IsAffineHom (f F b) := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (q F) b).flip inferInstance
    exact (A.opens i).property.preimage (f F b)⟩
  covers := (f F b).iSup_preimage_eq_top A.covers
  frame := actualRankOneFrame_pullback (O F A) A.frame (f F b)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b) A.covers

/-- Transition coefficients of the inherited frames are the literal
pullbacks of the original transition coefficients. -/
theorem actualStableLogarithmicFramesOfBaseChange_transition :
    coeff (V F A b) (actualStableLogarithmicFramesOfBaseChange F A b).frame =
      actualZariskiGluedLine_restrictTransition (O F A) (coeff (O F A) A.frame) (f F b) :=
  actualRankOneFrame_pullback_transition (O F A) A.frame (f F b)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b) A.covers

end Change

section Field

variable {K : Type} [Field K] [CharZero K] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev power (d : ℕ) :=
  actualZariskiGluedLine (O F A) (fun i j => coeff (O F A) A.frame i j ^ d)

set_option maxHeartbeats 1900000 in
-- Compare the inherited logarithmic powers across the full algebraic closure square.
/-- Exactness over the algebraic closure descends to every original
characteristic-zero field, with the specified logarithmic frames. -/
theorem exists_actualStableLogarithmicOrderedCech_positiveExact_of_field
    (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d, m ≤ d → actualOrderedCechPositiveExact
      (actualFiniteOrderedCechComplex
        ((affineGroundModuleSheafFunctor (q F)).obj (power F A d)) (O F A)) := by
  let L := AlgebraicClosure K
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let G := cartesianStableFamily F b
  let D := actualStableLogarithmicFramesOfBaseChange F A b
  let : IsProper (q F) := F.prestable.proper
  let : F.prestable.curve.IsSeparated := ⟨by
    rw [← terminal.comp_from (q F)]
    infer_instance⟩
  obtain ⟨n₀, ⟨c⟩⟩ := actualComponentList G
  obtain ⟨m, hm⟩ :=
    exists_actualStableGeometricLogarithmicOrderedCech_positiveExact_of_normalizedComparisons
      G c D hRange (actualStableNormalizedCanonicalConductorComparison G c)
        (actualStableNormalizedLogarithmicSpecialDivisorComparison_of_original G c)
  refine ⟨m, fun d hd => ?_⟩
  apply actualRankOnePowerSections_orderedCech_positiveExact_of_faithfullyFlat
    (IsPullback.of_hasPullback (q F) b) (O F A) A.frame d A.covers
    (fun i => (A.opens i).property)
  change actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
    ((affineGroundModuleSheafFunctor G.prestable.projection).obj
      (actualZariskiGluedLine (V F A b) (fun i j =>
        actualZariskiGluedLine_restrictTransition (O F A)
          (coeff (O F A) A.frame) (f F b) i j ^ d))) (V F A b))
  rw [← actualStableLogarithmicFramesOfBaseChange_transition F A b]
  exact hm d hd

/-- Native H¹ of the original logarithmic powers over the original field
vanishes eventually, including when the field is not algebraically closed. -/
theorem exists_actualStableLogarithmicNativeH1_zero_of_field
    (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d, m ≤ d →
      Subsingleton (actualNativeAffineModuleCohomology (q F) (power F A d) 1) := by
  obtain ⟨m, hm⟩ :=
    exists_actualStableLogarithmicOrderedCech_positiveExact_of_field F A hRange
  refine ⟨m, fun d hd => ?_⟩
  let : (power F A d).IsLocallyFree := actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  exact actualGroundAffineOrderedCechNativeH1_zero_of_positiveExact (q F) (power F A d)
    (O F A) A.covers (fun i => (A.opens i).property) (hm d hd)

end Field

section Local

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℚ R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))
private abbrev U := V F A (r (R := R))
private abbrev u :=
  actualZariskiGluedLine_restrictTransition (O F A) (coeff (O F A) A.frame) (f F (r (R := R)))

/-- On the closed fibre of a local rational base, the actual restricted
frame powers have zero native first cohomology for every sufficiently
large exponent. -/
theorem exists_actualStableLogarithmicClosedFibre_nativeH1_zero
    (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d → Subsingleton
      (actualNativeAffineModuleCohomology (pullback.snd (q F) (r (R := R)))
        (actualZariskiGluedLine (U F A) (fun i j => u F A i j ^ d)) 1) := by
  let b := r (R := R)
  let T := k (R := R)
  let : Algebra ℚ T := ((algebraMap R T).comp (algebraMap ℚ R)).toAlgebra
  let : CharZero T := algebraRat.charZero T
  let G := cartesianStableFamily F b
  let D := actualStableLogarithmicFramesOfBaseChange F A b
  obtain ⟨m, hm⟩ := exists_actualStableLogarithmicNativeH1_zero_of_field G D hRange
  refine ⟨m, fun d hd => ?_⟩
  dsimp only [u]
  rw [← actualStableLogarithmicFramesOfBaseChange_transition F A b]
  exact hm d hd

end Local

end WP.AlgebraicGeometry.MarkedCurves
