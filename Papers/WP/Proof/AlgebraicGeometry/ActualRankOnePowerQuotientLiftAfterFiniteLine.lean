import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineQuotientLift
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsFaithfullyFlatLift

/-! The original framed power lifts modulo a quotient using a finite relative line on a cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T] [IsLocalRing T]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    {L : X.Modules} {ι : Type} (O : ι → X.Opens)
    (A : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev c (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => c O A i j ^ d)
private abbrev res {U V : X.Opens} (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom

private theorem powerDiag (d : ℕ) (i : ι) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (c O A i i ^ d) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal O A i, one_pow]

private theorem powerCocycle (d : ℕ) (i j l : ι) :
    let W := O i ⊓ (O j ⊓ O l)
    res (show W ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (c O A i j ^ d) * res (show W ≤ O j ⊓ O l from inf_le_right) (c O A j l ^ d) =
      res (show W ≤ O i ⊓ O l from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (c O A i l ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow,
    actualOpenFrameTransition_cocycle O A i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

private abbrev v := pullback.fst q (Spec.algebraMap R T)
private abbrev q' := pullback.snd q (Spec.algebraMap R T)
private abbrev W (i : ι) := v (T := T) q ⁻¹ᵁ O i
private abbrev M (d : ℕ) := (Scheme.Modules.pullback (v (T := T) q)).obj (power O A d)
private abbrev r := Spec.algebraMap T (IsLocalRing.ResidueField T)
private abbrev j := pullback.fst (q' (T := T) q) (r (T := T))
private abbrev Z := pullback (q' (T := T) q) (r (T := T))

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2900000 in
-- Compare the pulled power on the finite-line source and the quotient in the original tower.
/-- The same original degree lifts along each affine quotient if its pullback has
zero native H¹ on the closed fibre of a faithfully flat finite-line cover. -/
theorem actualRankOnePowerSections_liftQuotient_after_finiteLine
    [IsProper q] [Flat q] [Module.FaithfullyFlat R T]
    (hO : iSup O = ⊤) (d : ℕ) {ρ : Polynomial ℚ →+* T}
    (f : pullback q (Spec.algebraMap R T) ⟶ Line ℚ T ρ) [IsFinite f]
    (hf : f ≫ toBase ℚ T ρ = q' (T := T) q)
    (hH1 : let _ := structureHasExt (Z (T := T) q)
      Subsingleton (((SheafOfModules.toSheaf (Z (T := T) q).ringCatSheaf).obj
        ((Scheme.Modules.pullback (j (T := T) q)).obj (M (T := T) q O A d))).H 1))
    {B : Type} [CommRing B] [Algebra R B] (hB : Function.Surjective (algebraMap R B))
    {Y : Scheme.{0}} (a : Y ⟶ X) (p : Y ⟶ Spec (CommRingCat.of B))
    (H₀ : IsPullback a p q (Spec.algebraMap R B)) :
    Function.Surjective (actualZariskiLinePowerSections_pullback O (c O A) a d) := by
  let H₁ := IsPullback.of_hasPullback q (Spec.algebraMap R T)
  let s := Spec.algebraMap T (B ⊗[R] T)
  let H₂ := IsPullback.of_hasPullback (q' (T := T) q) s
  let E := actualRankOneFrame_pullback O A (v (T := T) q) (Iso.refl _) hO
  let W₀ := W (T := T) q O
  have hW : iSup W₀ = ⊤ := (v (T := T) q).iSup_preimage_eq_top hO
  have htrans : (fun i j => (actualOpenFrameTransition W₀ E i j).val) =
      actualZariskiGluedLine_restrictTransition O (c O A) (v (T := T) q) :=
    actualRankOneFrame_pullback_transition O A (v (T := T) q) (Iso.refl _) hO
  let C := actualZariskiGluedLine W₀ (fun i j => (actualOpenFrameTransition W₀ E i j).val ^ d)
  let e : M (T := T) q O A d ≅ C :=
    actualZariskiLinePower_pullbackIso O A (v (T := T) q) hO d ≪≫
      eqToIso (congrArg (fun w => actualZariskiGluedLine W₀ (fun i j => w i j ^ d)) htrans.symm)
  let _ : C.IsLocallyFree := actualZariskiLinePower_locallyFree W₀ E hW d
  let _ : (M (T := T) q O A d).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso e.symm (inferInstance : C.IsQuasicoherent)
  let _ := structureHasExt (Z (T := T) q)
  let _ : Flat (f ≫ toBase ℚ T ρ) := by
    rw [hf]
    exact MorphismProperty.pullback_snd _ _ (inferInstance : Flat q)
  let A' := actualZariskiGluedLine_overFrame O (fun i j => c O A i j ^ d)
    (powerDiag O A d) (powerCocycle O A d)
  let D := actualRankOneFrame_pullback O A' (v (T := T) q) (Iso.refl _) hO
  have Hc : IsPullback (j (T := T) q) (pullback.snd (q' (T := T) q) (r (T := T)))
      (f ≫ toBase ℚ T ρ) (r (T := T)) := by
    rw [hf]
    exact IsPullback.of_hasPullback _ _
  have Hq : IsPullback (pullback.fst (q' (T := T) q) s) (pullback.snd (q' (T := T) q) s)
      (f ≫ toBase ℚ T ρ) s := by
    rw [hf]
    exact H₂
  have hr : Function.Surjective (algebraMap T (B ⊗[R] T)) :=
    Algebra.TensorProduct.includeRight_surjective T hB
  have hs := actualFiniteRelativeProjectiveLine_framedModule_liftQuotientSections f
    (M (T := T) q O A d) (W (T := T) q O) D hW Hc _ (𝟙 _) hH1 Hq _ (𝟙 _) hr
  exact actualRankOnePowerSections_pullback_surjective_of_faithfullyFlat_tower
    H₀ H₁ H₂ O A d hO hs

end WP.AlgebraicGeometry.MarkedCurves
