import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineQuotientLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicClosedFibreVanishing

/-! A finite relative projection permits lifts of all large logarithmic
powers along any actual quotient of the local base, including the base
change of a quotient from a smaller local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev M (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)

/-- The actual sheaf pulled from the original framed power is isomorphic
to the actual power with inherited logarithmic frames. -/
def actualStableLogarithmicFramedPower_baseChangeIso
    {T : Type} [CommRing T] (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (d : ℕ) :
    (Scheme.Modules.pullback (pullback.fst (q F) b)).obj (M F A d) ≅
      M (cartesianStableFamily F b) (actualStableLogarithmicFramesOfBaseChange F A b) d := by
  let D := actualStableLogarithmicFramesOfBaseChange F A b
  let v := pullback.fst (q F) b
  let V := fun i => v ⁻¹ᵁ O F A i
  have he : (fun i j => (actualOpenFrameTransition V D.frame i j).val) =
      actualZariskiGluedLine_restrictTransition (O F A) (u F A) v :=
    actualStableLogarithmicFramesOfBaseChange_transition F A b
  change (Scheme.Modules.pullback v).obj (M F A d) ≅
    actualZariskiGluedLine V (fun i j => (actualOpenFrameTransition V D.frame i j).val ^ d)
  have hc : (fun i j => (actualOpenFrameTransition V D.frame i j).val ^ d) =
      (fun i j => actualZariskiGluedLine_restrictTransition (O F A) (u F A) v i j ^ d) := by
    funext i j
    exact congrArg (fun a => a ^ d) (congrFun (congrFun he i) j)
  rw [hc]
  exact actualZariskiLinePower_pullbackIso (O F A) A.frame v A.covers d

private abbrev res {U V : (X F).Opens} (h : V ≤ U) := ((X F).presheaf.map (homOfLE h).op).hom

private theorem powerDiag (d : ℕ) (i : Fin A.size) :
    res F (show O F A i ≤ O F A i ⊓ O F A i from le_inf le_rfl le_rfl)
      (u F A i i ^ d) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal (O F A) A.frame i, one_pow]

private theorem powerCocycle (d : ℕ) (i j l : Fin A.size) :
    let W := O F A i ⊓ (O F A j ⊓ O F A l)
    res F (show W ≤ O F A i ⊓ O F A j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (u F A i j ^ d) * res F (show W ≤ O F A j ⊓ O F A l from inf_le_right)
        (u F A j l ^ d) =
      res F (show W ≤ O F A i ⊓ O F A l from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (u F A i l ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow,
    actualOpenFrameTransition_cocycle (O F A) A.frame i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

variable [IsLocalRing R] [Algebra ℚ R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.algebraMap R (k (R := R))
private abbrev j := pullback.fst (q F) (r (R := R))
private abbrev restrictedPower (d : ℕ) :=
  actualZariskiGluedLine (fun i => j F ⁻¹ᵁ O F A i) (fun i l =>
    actualZariskiGluedLine_restrictTransition (O F A) (u F A) (j F) i l ^ d)

set_option maxHeartbeats 2000000 in
-- Keep the original powered frame isomorphism in both actual Cartesian squares.
/-- A uniform bound works for every sheaf isomorphic to the indicated
power, and every actual quotient of the original local ring. -/
theorem exists_actualStableLogarithmicPower_liftQuotientSections
    (hRange : 2 < 2 * g + n) {ρ : Polynomial ℚ →+* R}
    (f : X F ⟶ Line ℚ R ρ) [IsFinite f] (hf : f ≫ toBase ℚ R ρ = q F) :
    ∃ m : ℕ, ∀ d, m ≤ d → ∀ (L : (X F).Modules) [L.IsQuasicoherent],
      (L ≅ M F A d) →
      ∀ (B : Type) [CommRing B] [Algebra R B], Function.Surjective (algebraMap R B) →
      ∀ (Y : Scheme.{0}) (v : Y ⟶ X F) (p : Y ⟶ Spec (CommRingCat.of B))
        (H : IsPullback v p (q F) (Spec.algebraMap R B)),
        Function.Surjective (actualGroundPullbackSection (q F) p v H.w L
          ((Scheme.Modules.pullback v).obj L) (𝟙 _) ⊤) := by
  obtain ⟨m, hm⟩ := exists_actualStableLogarithmicClosedFibre_nativeH1_zero F A hRange
  refine ⟨m, ?_⟩
  intro d hd L inst e B _ _ hr Y v p H
  let : Flat (f ≫ toBase ℚ R ρ) := by rw [hf]; exact F.prestable.flat
  let D (i : Fin A.size) := (SheafOfModules.overFunctor (X F).ringCatSheaf (O F A i)).mapIso e ≪≫
    actualZariskiGluedLine_overFrame (O F A) (fun a b => u F A a b ^ d)
      (powerDiag F A d) (powerCocycle F A d) i
  let p₀ := pullback.snd (q F) (r (R := R))
  have H₀ : IsPullback (j F) p₀ (f ≫ toBase ℚ R ρ) (r (R := R)) := by
    rw [hf]
    exact IsPullback.of_hasPullback _ _
  let Z := pullback (q F) (r (R := R))
  let := structureHasExt Z
  let e₀ : (Scheme.Modules.pullback (j F)).obj L ≅ restrictedPower F A d :=
    (Scheme.Modules.pullback (j F)).mapIso e ≪≫
      actualZariskiLinePower_pullbackIso (O F A) A.frame (j F) A.covers d
  have H' : IsPullback v p (f ≫ toBase ℚ R ρ) (Spec.algebraMap R B) := by
    rw [hf]
    exact H
  exact actualFiniteRelativeProjectiveLine_framedModule_liftQuotientSections f L
    (O F A) D A.covers H₀ (restrictedPower F A d) e₀.hom (hm d hd) H'
    ((Scheme.Modules.pullback v).obj L) (𝟙 _) hr

end WP.AlgebraicGeometry.MarkedCurves
