import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineResidueLift
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers

/-! Lifting every true powered section across the actual residue square
of a finite relative projective-line projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R] {ρ : Polynomial K →+* R}
    {X Y : Scheme.{0}} (f : X ⟶ Line K R ρ) {g : Y ⟶ X} {L : X.Modules} {ι : Type}

private abbrev q := f ≫ toBase K R ρ
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))

variable (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev P (i : ι) := g ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) g
private abbrev M (d : ℕ) := actualZariskiGluedLine O (fun i j => u O F i j ^ d)
private abbrev N (d : ℕ) := actualZariskiGluedLine (P (g := g) O)
    (fun i j => v (g := g) O F i j ^ d)

private abbrev res {U V : X.Opens} (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom

private theorem powerDiag (d : ℕ) (i : ι) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u O F i i ^ d) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal O F i, one_pow]

private theorem powerCocycle (d : ℕ) (i j l : ι) :
    let W := O i ⊓ (O j ⊓ O l)
    res (show W ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (u O F i j ^ d) * res (show W ≤ O j ⊓ O l from inf_le_right) (u O F j l ^ d) =
      res (show W ≤ O i ⊓ O l from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (u O F i l ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow,
    actualOpenFrameTransition_cocycle O F i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

set_option maxHeartbeats 1150000 in
-- The adjunction agrees pointwise with the original powered coefficients.
/-- Native residue H¹ vanishing suffices to lift genuine powered sections on
a finite source over the original relative line, over any local ground ring. -/
theorem actualFiniteRelativeProjectiveLine_powerSections_liftResidue
    [IsFinite f] [Flat (q f)] {p : Y ⟶ Spec (CommRingCat.of (k (R := R)))}
    (H : IsPullback g p (q f) (r (R := R))) (d : ℕ) (hO : iSup O = ⊤)
    [HasExt.{0} (AdditiveSheaves Y)]
    (hH1 : Subsingleton (((SheafOfModules.toSheaf Y.ringCatSheaf).obj (N (g := g) O F d)).H 1)) :
    Function.Surjective (actualZariskiLinePowerSections_pullback O (u O F) g d) := by
  let : (M O F d).IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let e := (actualZariskiLinePower_pullbackIso O F g hO d).hom
  let τ := actualGroundPullbackSection (q f) p g H.w (M O F d) (N (g := g) O F d) e ⊤
  let A (i : ι) := actualZariskiGluedLine_overFrame O (fun j k => u O F j k ^ d)
    (powerDiag O F d) (powerCocycle O F d) i
  have hSurj : Function.Surjective τ :=
    actualFiniteRelativeProjectiveLine_framedModule_liftResidueSections f (M O F d)
      O A hO H (N (g := g) O F d) e hH1
  intro s
  obtain ⟨a, ha⟩ := hSurj s
  refine ⟨a, ?_⟩
  have hCoeff : τ a = actualZariskiLinePowerSections_pullback O (u O F) g d a := by
    apply Subtype.ext
    funext i
    exact actualZariskiLinePower_pullbackIso_adjoint_coefficient O F g hO d a i
  exact hCoeff.symm.trans ha

end WP.AlgebraicGeometry.MarkedCurves
