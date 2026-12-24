import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFibreCohomologyFieldChange
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! A proper family's native residue arithmetic genus is unchanged after
base change, so its constructible rank loci descend along actual covers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The arithmetic genus rank computed from the actual residue curve. -/
def actualFamilyResidueGenus {X S : Scheme.{0}} (p : X ⟶ S) (s : S) : ℕ :=
  Module.finrank (S.residueField s) (nativeStructureCohomology (p.fiberToSpecResidueField s) 1)

set_option maxHeartbeats 140000 in
-- The residue-field scalar action is compared on the actual Cartesian fibres.
/-- The native genus rank at a point of the actual pullback agrees with that
at the image point, including residue field extensions. -/
theorem actualFamilyResidueGenus_pullback {X S T : Scheme.{0}}
    (p : X ⟶ S) [IsProper p] (v : T ⟶ S) (t : T) :
    actualFamilyResidueGenus (pullback.snd p v) t = actualFamilyResidueGenus p (v t) := by
  let A := S.residueField (v t)
  let B := T.residueField t
  let : Algebra A B := (v.residueFieldMap t).hom.toAlgebra
  let q := p.fiberToSpecResidueField (v t)
  let r := (pullback.snd p v).fiberToSpecResidueField t
  let : IsProper q := inferInstanceAs (IsProper (pullback.snd p (S.fromSpecResidueField (v t))))
  let H := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback p v) t
  have h := properNativeStructureH1_fieldChange (K := A) (L := B) (q := q) (p := r) H
  change Module.finrank B (nativeStructureCohomology r 1) =
    Module.finrank A (nativeStructureCohomology q 1)
  exact h.finrank_eq.symm.trans Module.finrank_baseChange

/-- Constructibility of a native genus level of the actual pulled-back
proper family descends across a quasi-compact, surjective finite-presentation map. -/
theorem isConstructible_actualFamilyResidueGenus_eq_of_cover {X S T : Scheme.{0}}
    (p : X ⟶ S) [IsProper p] (v : T ⟶ S) [Surjective v] [QuasiCompact v]
    [LocallyOfFinitePresentation v] [CompactSpace S] [QuasiSeparatedSpace S] (n : ℕ)
    (h : IsConstructible {t : T | actualFamilyResidueGenus (pullback.snd p v) t = n}) :
    IsConstructible {s : S | actualFamilyResidueGenus p s = n} := by
  have hc := v.isConstructible_image h
  convert hc using 1
  ext s
  constructor
  · intro hs
    obtain ⟨t, rfl⟩ := v.surjective s
    exact ⟨t, (actualFamilyResidueGenus_pullback p v t).trans hs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact (actualFamilyResidueGenus_pullback p v t).symm.trans ht

end WP.AlgebraicGeometry.MarkedCurves
