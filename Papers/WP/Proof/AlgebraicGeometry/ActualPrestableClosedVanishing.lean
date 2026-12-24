import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableStabilityCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicClosedFibreVanishing

/-! Only the closed fibre needs to have finite geometric stabilizers for
eventual vanishing of the inherited logarithmic powers on that fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

private abbrev coeff {X : Scheme.{0}} {M : X.Modules} {ι : Type} (U : ι → X.Opens)
    (G : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (i j : ι) : Γ(X, U i ⊓ U j) := actualOpenFrameTransition U G i j

section Change

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (A : LogarithmicFiniteFrames F)
  (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev q := F.projection
private abbrev f := pullback.fst (q F) b
private abbrev V (i : Fin A.size) := f F b ⁻¹ᵁ O F A i

/-- Actual logarithmic frames inherited along an arbitrary affine ground change. -/
def changeFrames :
    LogarithmicFiniteFrames (cartesianPrestableFamily F b) where
  size := A.size
  opens i := ⟨V F A b i, by
    let : IsAffineHom (f F b) := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (q F) b).flip inferInstance
    exact (A.opens i).property.preimage (f F b)⟩
  covers := (f F b).iSup_preimage_eq_top A.covers
  frame := actualRankOneFrame_pullback (O F A) A.frame (f F b)
    (canonicalLogarithmicLine_baseChangeIso F b) A.covers

/-- Transition coefficients of the inherited frames are the literal
pullbacks of the original transition coefficients. -/
theorem changeFrames_transition :
    coeff (V F A b) (changeFrames F A b).frame =
      actualZariskiGluedLine_restrictTransition (O F A) (coeff (O F A) A.frame) (f F b) :=
  actualRankOneFrame_pullback_transition (O F A) A.frame (f F b)
    (canonicalLogarithmicLine_baseChangeIso F b) A.covers

end Change

section Local

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℚ R] {g n : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (A : LogarithmicFiniteFrames F)

private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))
private abbrev U := V F A (r (R := R))
private abbrev u :=
  actualZariskiGluedLine_restrictTransition (O F A) (coeff (O F A) A.frame) (f F (r (R := R)))

def ClosedStable : Prop := HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F (r (R := R)))

/-- On the closed fibre of a local rational base, the actual restricted
frame powers have zero native first cohomology for every sufficiently
large exponent. -/
theorem closed_vanishing (hc : ClosedStable F)
    (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d → Subsingleton
      (actualNativeAffineModuleCohomology (pullback.snd (q F) (r (R := R)))
        (actualZariskiGluedLine (U F A) (fun i j => u F A i j ^ d)) 1) := by
  let b := r (R := R)
  let T := k (R := R)
  let : Algebra ℚ T := ((algebraMap R T).comp (algebraMap ℚ R)).toAlgebra
  let : CharZero T := algebraRat.charZero T
  let G : StableMarkedCurveFamily _ g n := ⟨cartesianPrestableFamily F b, hc⟩
  let E := changeFrames F A b
  let D : ActualStableLogarithmicFiniteFramesArbitraryBase G :=
    ⟨E.size, E.opens, E.covers, E.frame⟩
  obtain ⟨m, hm⟩ := exists_actualStableLogarithmicNativeH1_zero_of_field G D hRange
  refine ⟨m, fun d hd => ?_⟩
  dsimp only [u]
  rw [← changeFrames_transition F A b]
  exact hm d hd

end Local

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
