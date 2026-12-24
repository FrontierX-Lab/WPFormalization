import Papers.WP.Proof.AlgebraicGeometry.ActualNonzeroSpecialCoefficient

/-! Specialize actual sections in the original frames before changing coordinates. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

section Power

variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ Spec (CommRingCat.of R))
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "r" => Spec.algebraMap R (ResidueField R)
local notation "j" => pullback.fst q r

theorem exists_nonzero_power_coefficient [GeometricallyReduced q]
    {d : ℕ} (a : actualZariskiLinePowerSections O u d)
    (ha : actualZariskiLineSectionRing_pullback O u j
      (DirectSum.of (actualZariskiLinePowerSections O u) d a) ≠ 0) :
    ∃ (i : ι) (x : genericPoints ↥(q.fiber (closedPoint R))),
      q.fiberι (closedPoint R) x.val ∈ X.basicOpen (a.val i) := by
  rw [actualZariskiLineSectionRing_pullback_of] at ha
  by_contra h
  have hz : actualZariskiLinePowerSections_pullback O u j d a = 0 := by
    apply Subtype.ext
    funext i
    change (j).app (⊤ ⊓ O i) (a.val i) = 0
    exact Classical.byContradiction fun hn =>
      h ⟨i, exists_special_generic_of_residue_nonzero q (a.val i) hn⟩
  exact ha (by rw [hz, map_zero]; rfl)

end Power

end WP.AlgebraicGeometry.MarkedCurves
