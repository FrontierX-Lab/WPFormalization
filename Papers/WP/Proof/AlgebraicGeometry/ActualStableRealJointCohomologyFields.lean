import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSmoothRepresentatives

/-! Even real cohomology on stable charts, with the empty space at excluded indices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External
variable {g n : ℕ}

/-- The first three dependent fields of DMClasses, independently of the WP comparison. -/
structure EvenCohomologyFields where
  Carrier : Type
  [ring : CommRing Carrier]
  [algebra : Algebra ℝ Carrier]

attribute [instance] EvenCohomologyFields.ring EvenCohomologyFields.algebra

def EvenCohomologyFields.ofDM (D : DMClasses.{0} g n) : EvenCohomologyFields :=
  { Carrier := D.Carrier, ring := D.ring, algebra := D.algebra }

def stableAlgebra (h : WP.Stable g n) : EvenCohomologyFields :=
  { Carrier := Carrier h, ring := ring h, algebra := algebra h }

open Classical in
def classAlgebra (g n : ℕ) : EvenCohomologyFields :=
  if h : WP.Stable g n then stableAlgebra h else { Carrier := Empty → ℝ }

theorem classAlgebra_stable (h : WP.Stable g n) :
    classAlgebra g n = stableAlgebra h := by
  rw [classAlgebra,dite_eq_left h]

theorem classAlgebra_outside (h : ¬ WP.Stable g n) :
    (classAlgebra g n).Carrier = (Empty → ℝ) := by
  rw [classAlgebra,dite_eq_right h]

theorem stableAlgebra_carrier (h : WP.Stable g n) :
    (stableAlgebra h).Carrier = (charts h).C.evenCohomologyRing := rfl

theorem stableAlgebra_ring (h : WP.Stable g n) :
    (stableAlgebra h).ring = (charts h).C.evenCohomologyCommRing := rfl

theorem stableAlgebra_algebra (h : WP.Stable g n) :
    (stableAlgebra h).algebra = (charts h).C.evenCohomologyAlgebra := rfl

/-- The actual compact cohomology family. Identification of the analytic WP form
with its logarithmic representative remains a distinct comparison. -/
def cohomologyData : ∀ g n, DMClasses.{0} g n := jointClasses smoothRepresentatives

theorem cohomologyData_stable (h : WP.Stable g n) :
    cohomologyData g n = classesFromCusp h (smoothCusp h) (smoothCuspLaw h) := by
  obtain ⟨w,c,he⟩ := smooth_classes_atlas g n h
  exact he.trans (classesFromCusp_eq h w _ c _)

theorem cohomologyData_fields (g n : ℕ) :
    EvenCohomologyFields.ofDM (cohomologyData g n) = classAlgebra g n := by
  by_cases h : WP.Stable g n
  · rw [cohomologyData_stable h,classAlgebra_stable h]
    rfl
  rw [cohomologyData,jointClasses,classAlgebra,dite_eq_right h,dite_eq_right h]
  rfl

theorem cohomologyData_atlas : OnJointAtlas cohomologyData :=
  fun _ _ h => ⟨_,_,cohomologyData_stable h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
