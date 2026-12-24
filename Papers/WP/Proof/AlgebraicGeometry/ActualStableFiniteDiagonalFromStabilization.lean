import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedDiagonalClosed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedFinitePresentation

/-! Properness of the actual one-marked diagonal follows from the
unmarked diagonal, including the locus requiring stabilization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)

variable {g : ℕ} (h : 2 < 2 * g) {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ U) (F G : StableMarkedCurveFamily S g 1)

private abbrev R := forgetPoint h
private abbrev X := overGround s F
private abbrev Y := overGround s G
private abbrev X' := (R h).obj (X s F)
private abbrev Y' := (R h).obj (Y s G)

private abbrev stable : StableMarkedCurveFamily S g 0 :=
  (actualForgetOnlyMarkStableFunctor s h).obj F
variable {P Q : Over S}
    (e : (actualStableMarkedIsomorphismFppfSheaf
      (stable h s F) (stable h s G)).obj.RepresentableBy P)
    (f : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Q)

include e f in
/-- A closed immersion of the actual representing schemes. It is induced
by stabilizing the original families, without a stability hypothesis on the
unmarked curve before contraction. -/
theorem exists_retainedDiagonal_closed [LocallyOfFiniteType P.hom] [LocallyOfFiniteType Q.hom] :
    ∃ j : Q ⟶ P, IsClosedImmersion j.left := by
  let _ : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  let _ : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  obtain ⟨b, ha⟩ := exists_diagonalSpan s (stable h s F) (stable h s G) e
  obtain ⟨d, hc⟩ := exists_diagonalSpan s F G f
  let a := (overGround s (stable h s F)).pullMap P.hom
  let c := (X s F).pullMap Q.hom
  obtain ⟨w, ⟨hw, hw'⟩, _⟩ := ha.2 ((R h).map c) ((R h).map d) hc.1
  have hw₁ : w.baseMap ≫ P.hom = Q.hom := congrArg Arrow.baseMap hw
  refine ⟨Over.homMk w.baseMap hw₁, ?_⟩
  exact retainedDiagonal_closed h s F G a b c d w hw hw' ha hc

include e in
/-- Any finite comparison of the two stabilized families provides a
finite proper comparison of the two original one-marked families. -/
theorem exists_actualStableFiniteDiagonal_of_stabilization [IsFinite P.hom] :
    ∃ Q : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Q) ∧
      IsProper Q.hom ∧ IsFinite Q.hom ∧ FormallyUnramified Q.hom ∧
      LocallyOfFinitePresentation Q.hom := by
  obtain ⟨Q, ⟨v⟩, _, hl, hu, _⟩ := exists_actualStableMarkedRepresentative_finitePresentation
    F G s (by omega)
  obtain ⟨j, hj⟩ := exists_retainedDiagonal_closed h s F G e v
  have hf : IsFinite Q.hom := by
    rw [← Over.w j]
    infer_instance
  exact ⟨Q, ⟨v⟩, inferInstance, hf, hu, hl⟩

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
