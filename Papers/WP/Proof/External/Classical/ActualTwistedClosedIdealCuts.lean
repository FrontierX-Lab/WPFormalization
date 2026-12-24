import Papers.WP.Proof.External.Classical.ActualFinitePointTwistTrivial
import Papers.WP.Proof.External.Classical.ActualSurfaceTwistsFromSchemeModules

/-!
# Twisting the genuine ideal sequence and the positive-axis restrictions

All negative twists use the original framed powers. A single positive-axis
restriction at each exponent supplies the corresponding entire row, and
the finite point quotient remains the same scheme at every step.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.ModuleHomSheaf WP.AlgebraicGeometry
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.SectionConormal

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    (L : X.Modules) {ι : Type} (O : ι → X.Opens) (ho : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

include ho F in
/-- No restriction exactness input is required for a closed immersion.
Its twist uses the actual direct image of the structure module. -/
theorem twisted_closed_ideal_sequence {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] :
    RestrictionSequence (homSheaf X L (ideal i)) (homSheaf X L (unit X))
      (homSheaf X L ((Scheme.Modules.pushforward i).obj (unit Z))) :=
  (closed_ideal_sequence i).twist L O ho F

include ho F in
/-- On a finite cut the quotient automatically identifies with the
same point module, independently of the chosen line bundle. -/
theorem twisted_point_ideal_sequence (C : SurfacePointCut q) :
    RestrictionSequence (homSheaf X L (ideal C.i)) (homSheaf X L (unit X)) (pointSheaf C) := by
  let : IsClosedImmersion C.i := C.closed
  exact (closed_ideal_sequence C.i).twistPoint (C := C) L O ho F

include ho F in
/-- The point degree is the actual Euler change for every line twist.
No cohomology hypotheses on the finite point support are required. -/
theorem twisted_point_ideal_euler [IsProper q] (C : SurfacePointCut q)
    (ha : CurveFinite q (homSheaf X L (ideal C.i)))
    (hb : CurveFinite q (homSheaf X L (unit X))) :
    hb.terms.euler = ha.terms.euler + (actualProperCycleDegree q C.cycle : ℝ) := by
  rw [C.degree_eq, Int.cast_natCast]
  exact ((twisted_point_ideal_sequence L O ho F C).point ha hb).euler

include ho F in
/-- The XY and XX quotients along all negative powers follow from the
original sequence at exponent zero. -/
theorem negative_power_point_sequence {A B : X.Modules} {C : SurfacePointCut q}
    (h : RestrictionSequence A B (pointSheaf C)) (i : ℕ) :
    RestrictionSequence (negativeTwist L A O F i) (negativeTwist L B O F i) (pointSheaf C) :=
  h.twistPoint (columnPower L O F i) O ho (actualFramedLinePower_overFrame L O F i)

include ho F in
/-- A closed-curve restriction on the positive M-axis extends to all
negative L-powers on the surface grid. -/
theorem twistGrid_column_sequence (M : X.Modules) {κ : Type} (P : κ → X.Opens)
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (P j)))
    (j : ℕ) {B : X.Modules}
    (h : RestrictionSequence (columnPower M P G j) (columnPower M P G (j + 1)) B)
    (i : ℕ) : RestrictionSequence (twistGrid L M O P F G i j)
      (twistGrid L M O P F G i (j + 1)) (negativeTwist L B O F i) :=
  h.twist (columnPower L O F i) O ho (actualFramedLinePower_overFrame L O F i)

end WP.NefFoundations.NativeCuts
