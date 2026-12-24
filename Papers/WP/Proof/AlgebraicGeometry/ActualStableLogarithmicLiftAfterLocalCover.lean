import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicQuotientLift
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsFaithfullyFlatLift
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! Descend the actual high-power section lifts from one faithfully flat
local cover. Its closed fibre need not be the changed closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R : Type} [CommRing R] [Algebra ℚ R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev M (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)

set_option maxHeartbeats 2200000 in
-- The base-change comparison crosses three affine scalar maps and two actual frame atlases.
/-- Let the original stable curve admit a finite projection after a
faithfully flat extension to a local ring. Over the original ground, every
sufficiently high logarithmic power lifts along every affine quotient. -/
theorem exists_actualStableLogarithmicPower_lifts_of_localCover
    (hRange : 2 < 2 * g + n) {T : Type} [CommRing T] [IsLocalRing T]
    (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hff : (Spec.preimage b).hom.FaithfullyFlat)
    {ρ : Polynomial ℚ →+* T}
    (f : pullback (q F) b ⟶ Line ℚ T ρ) [IsFinite f]
    (hf : f ≫ toBase ℚ T ρ = pullback.snd (q F) b) :
    ∃ m : ℕ, ∀ d, m ≤ d → ∀ (K : Type) [CommRing K] [Algebra R K],
      Function.Surjective (algebraMap R K) →
      ∀ (Y : Scheme.{0}) (a : Y ⟶ X F) (p : Y ⟶ Spec (CommRingCat.of K)),
        IsPullback a p (q F) (Spec.algebraMap R K) →
        Function.Surjective (actualZariskiLinePowerSections_pullback (O F A) (u F A) a d) := by
  let : Algebra R T := (Spec.preimage b).hom.toAlgebra
  let : Module.FaithfullyFlat R T := hff
  let : Algebra ℚ T := ((algebraMap R T).comp (algebraMap ℚ R)).toAlgebra
  let : IsProper (q F) := F.prestable.proper
  let G := cartesianStableFamily F b
  let D := actualStableLogarithmicFramesOfBaseChange F A b
  let q' := pullback.snd (q F) b
  let v := pullback.fst (q F) b
  have H₁ : IsPullback v q' (q F) (Spec.algebraMap R T) := by
    rw [show Spec.algebraMap R T = b from Spec.map_preimage b]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨m, hm⟩ := exists_actualStableLogarithmicPower_liftQuotientSections G D hRange f hf
  refine ⟨m, ?_⟩
  intro d hd K _ _ hK Y a p H₀
  let B := K ⊗[R] T
  let r := Spec.algebraMap T B
  let H₂ := IsPullback.of_hasPullback q' r
  let : (M F A d).IsLocallyFree := actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  let L := (Scheme.Modules.pullback v).obj (M F A d)
  let e := actualStableLogarithmicFramedPower_baseChangeIso F A b d
  let : (M G D d).IsLocallyFree := actualZariskiLinePower_locallyFree (O G D) D.frame D.covers d
  let : L.IsQuasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso e.symm
    (inferInstance : (M G D d).IsQuasicoherent)
  have hr : Function.Surjective (algebraMap T B) :=
    Algebra.TensorProduct.includeRight_surjective T hK
  have hs := hm d hd L e B hr (pullback q' r) (pullback.fst q' r) (pullback.snd q' r) H₂
  exact actualRankOnePowerSections_pullback_surjective_of_faithfullyFlat_tower
    H₀ H₁ H₂ (O F A) A.frame d A.covers hs

end WP.AlgebraicGeometry.MarkedCurves
