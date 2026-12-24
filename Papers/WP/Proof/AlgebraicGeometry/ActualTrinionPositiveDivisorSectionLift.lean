import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueOrderedCechH1
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionDivisorCechSectionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionDivisorFlatCechCover

/-! The original trinion's positive line section lift needs only the
remaining positive Čech cohomology inputs on the original affine cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
  (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)

private abbrev k (R : Type) [CommRing R] [IsLocalRing R] := IsLocalRing.ResidueField R
private abbrev y (R : Type) [CommRing R] [IsLocalRing R] :=
  Spec.map (CommRingCat.ofHom (algebraMap R (k R)))
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev B := cartesianStableFamily (A F) (y R)
private abbrev X := (A F).prestable.curve
private abbrev Y := (B F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev p := (B F).prestable.projection
private abbrev j := pullback.fst (q F) (y R)
private abbrev H := IsPullback.of_hasPullback (q F) (y R)
private abbrev M := actualSingleMarkDivisorLine (A F) 2
private abbrev N := actualSingleMarkDivisorLine (B F) 2
private abbrev e := (actualSingleMarkDivisorLine_baseChangeIso (A F) (y R) 2).hom
private abbrev τ := actualGroundPullbackSection (q F) (p F) (j F) (H F).w
  (M F) (N F) (e F) ⊤

variable {m : ℕ} (U : Fin m → (X F).Opens)

private abbrev V (i : Fin m) := j F ⁻¹ᵁ U i
private abbrev C :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (q F)).obj (M F)) U
private abbrev D :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (p F)).obj (N F)) (V F U)
private abbrev Q (a : ℕ) :=
  (LinearMap.ker ((C F U).d (a + 1) (a + 2)).hom) ⧸
    LinearMap.range (actualCechDifferentialToCycles (C F U) a)
private def higherExact {K : Type} [CommRing K] (C : CochainComplex (ModuleCat.{0} K) ℕ) : Prop :=
  ∀ j : ℕ, Function.Exact (fun x : C.X (j + 1) => (C.d (j + 1) (j + 2)).hom x)
    (fun x : C.X (j + 2) => (C.d (j + 2) (j + 3)).hom x)

omit [IsLocalRing R] in
private theorem cover_flat (hAff : ∀ t, IsAffineOpen (U t))
    (hFrames : ∀ t, Nonempty ((M F).restrict (U t).ι ≅
      SheafOfModules.unit (U t).toScheme.ringCatSheaf)) (a : ℕ) :
    Module.Flat R ((C F U).X a) := by
  let : IsProper (q F) := (A F).prestable.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  apply actualFiniteOrderedCechComplex_flat
  intro s _
  exact actualSingleMarkDivisor_framedSubopenSections_flat (A F) 2
    (iInf_le (fun i => U (s i)) 0) (IsAffineOpen.iInf (fun i => hAff (s i))) (hFrames (s 0)).some

set_option maxHeartbeats 1200000 in
-- The comparison retains the actual Cartier line and its actual fibre coefficient sheaf.
/-- The closed-fibre map of the true positive Cartier line sections is
surjective if its finite positive Čech cohomology and its residue exactness
above degree one are established on the original framed affine cover. -/
theorem actualTrinionPositiveDivisorSection_surjective_of_affineCech_higherExact
    (hU : iSup U = ⊤) (hAff : ∀ t, IsAffineOpen (U t))
    (hFrames : ∀ t, Nonempty ((M F).restrict (U t).ι ≅
      SheafOfModules.unit (U t).toScheme.ringCatSheaf))
    (hFinite : ∀ a, Module.Finite R (Q F U a)) (hHigher : higherExact (D F U)) :
    Function.Surjective (τ F) := by
  refine actualSingleMarkDivisorSection_surjective_of_affineOrderedCech (A F) 2 U hU hAff
    (cover_flat F U hAff hFrames) hFinite ?_
  intro a
  cases a with
  | zero =>
    exact actualGenusZeroTrinionFibre_orderedCech_exact_one F (k R) (y R) (V F U)
      ((j F).iSup_preimage_eq_top hU)
  | succ a => exact hHigher a

end WP.AlgebraicGeometry.MarkedCurves
