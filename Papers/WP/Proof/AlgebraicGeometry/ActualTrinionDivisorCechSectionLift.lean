import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleCechBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorBaseChange

/-! Lifting sections of the original positive marked Cartier line from its
actual closed fibre through the original finite affine Čech complex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {g n : ℕ}
private abbrev k := IsLocalRing.ResidueField R
private abbrev y := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))

variable (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin n)
private abbrev G := cartesianStableFamily F (y (R := R))
private abbrev q := F.prestable.projection
private abbrev p := (G F).prestable.projection
private abbrev j := pullback.fst (q F) (y (R := R))
private abbrev M := actualSingleMarkDivisorLine F i
private abbrev N := actualSingleMarkDivisorLine (G F) i
private abbrev e := (actualSingleMarkDivisorLine_baseChangeIso F (y (R := R)) i).hom
private abbrev H := IsPullback.of_hasPullback (q F) (y (R := R))

variable {m : ℕ} (U : Fin m → F.prestable.curve.Opens)
private abbrev C :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (q F)).obj (M F i)) U
private abbrev D :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (p F)).obj (N F i))
    (fun t => j F ⁻¹ᵁ U t)

set_option maxHeartbeats 1500000 in
-- The residue family, line and section map are the original Cartesian pullbacks.
/-- Once the finite positive Čech cohomology and the exact residue complex
are known for the original line, its true closed-fibre sections lift. -/
theorem actualSingleMarkDivisorSection_surjective_of_affineOrderedCech
    (hU : iSup U = ⊤) (hAff : ∀ t, IsAffineOpen (U t))
    (hFlat : ∀ a, Module.Flat R ((C F i U).X a))
    (hFinite : ∀ a, Module.Finite R
      ((LinearMap.ker ((C F i U).d (a + 1) (a + 2)).hom) ⧸
        LinearMap.range (actualCechDifferentialToCycles (C F i U) a)))
    (hExact : actualOrderedCechPositiveExact (D F i U)) :
    Function.Surjective (actualGroundPullbackSection (q F) (p F) (j F) (H F).w
      (M F i) (N F i) (e F i) ⊤) := by
  let : IsProper (q F) := F.prestable.proper
  let : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let : (M F i).IsLocallyFree := actualSingleMarkDivisorLine_locallyFree_over_any_base F i
  exact actualGroundPullbackTopSections_surjective_of_affineOrderedCech (H F)
    (M F i) (N F i) (e F i) U hU hAff hFlat hFinite hExact

end WP.AlgebraicGeometry.MarkedCurves
