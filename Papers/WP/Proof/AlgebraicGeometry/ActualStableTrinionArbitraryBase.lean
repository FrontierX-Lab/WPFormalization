import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionFiniteModelTrivialization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionOfLineFibres

/-! The original ordered trinion is terminal over an arbitrary complex
scheme, by its finite-coefficient model and compatible affine comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

private theorem exists_actualStableTrinionAffineMarkedIso_of_algebra (R : Type) [CommRing R]
    [Algebra ℂ R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3) :
    let y := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    Nonempty (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism ℂ) y)
      F.prestable.marks (originalRelativeMark ℂ y)) := by
  obtain ⟨v, Z, p, E, b, hb, hSm, hP, hE, hRead, hD, hFibres⟩ :=
    exists_actualStableTrinionAllFibreFiniteCoefficientModel R F
  let A := affineFiniteCoefficientAlgebra ℂ R v
  let z := Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  have _ : SmoothOfRelativeDimension 1 p := hSm
  have _ : IsProper p := hP
  let G := actualStableTrinion_of_lineFibres z p b hb hD hFibres
  exact exists_actualStableTrinion_markedIso_of_finiteCoefficientModel R F v G E hE hRead

/-- Every actual trinion over an arbitrary affine complex base is the
ordered original marked relative line. -/
theorem exists_actualStableTrinionAffineMarkedIso (R : Type) [CommRing R]
    (y : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3) :
    Nonempty (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism ℂ) y)
      F.prestable.marks (originalRelativeMark ℂ y)) := by
  let _ : Algebra ℂ R := ((Spec.preimage y).hom).toAlgebra
  have hy : Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = y := Spec.map_preimage y
  rw [← hy]
  exact exists_actualStableTrinionAffineMarkedIso_of_algebra R F

/-- The original ordered stable trinion has the marked relative line
isomorphism over every complex base scheme. -/
theorem exists_actualStableTrinionMarkedIso {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 3) :
    Nonempty (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism ℂ) y)
      F.prestable.marks (originalRelativeMark ℂ y)) :=
  exists_actualStableTrinion_markedIso_from_affines exists_actualStableTrinionAffineMarkedIso y F

/-- The marked original trinion isomorphism is unique over any complex
base, regardless of its finiteness properties. -/
@[instance_reducible]
def actualStableTrinionMarkedIso_unique {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 3) :
    Unique (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism ℂ) y)
      F.prestable.marks (originalRelativeMark ℂ y)) := by
  let h := originalRelativeMark_trivialization_subsingleton ℂ y
    F.prestable.projection F.prestable.marks
  exact ⟨⟨(exists_actualStableTrinionMarkedIso y F).some⟩, fun _ ↦ h.allEq _ _⟩

/-- The genuine original relative trinion is terminal in the whole stable
three-marked groupoid over an arbitrary complex base scheme. -/
def actualStableTrinion_isTerminal {S : Scheme.{0}} (y : S ⟶ Spec (CommRingCat.of ℂ)) :
    IsTerminal (originalRelativeTrinionStableFamily y) := by
  apply IsTerminal.ofUniqueHom (fun F ↦ (actualStableTrinionMarkedIso_unique y F).default)
  intro F a
  exact (actualStableTrinionMarkedIso_unique y F).uniq a

end WP.AlgebraicGeometry.MarkedCurves
