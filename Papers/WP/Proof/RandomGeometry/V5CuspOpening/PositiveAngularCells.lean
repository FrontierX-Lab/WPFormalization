import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.StrictBoundary

/-! The BMZ angular polytope in a branch at the target boundary. The
target sends angle zero along each incident edge. A red inner vertex is
described by its two child angles and the actual third angle. Reference:
Budd–Meeusen–Zonneveld, arXiv:2512.09722v1, equations (4)–(5). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open MeasureTheory Set

namespace WP.V5.CuspOpening
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common

/-- The original BMZ edge inequality is explicit at the incoming edge;
the cut-off at an actual white cusp sends angle zero. -/
def positiveBranchAngles (θ : ℝ) : (s : Shape) → Coordinates s → Prop
  | .nil, _ => 0 ≤ θ ∧ θ+0 < Real.pi
  | .node () l r, x =>
    let a := (firstAngles l r x).1
    let b := (firstAngles l r x).2
    let parent := Real.pi-a-b
    0 ≤ θ ∧ 0 < a ∧ 0 < b ∧ 0 < parent ∧ θ+parent < Real.pi ∧
      positiveBranchAngles a l (leftCoordinates l r x) ∧
      positiveBranchAngles b r (rightCoordinates l r x)

/-- Both angle conventions specify exactly the same genuine open cell
in the SAME two free coordinates at every red inner vertex. -/
theorem positive_branch_angles_iff_strict (s : Shape) (θ : ℝ) (x : Coordinates s) :
    positiveBranchAngles θ s x ↔ StrictAdmissible θ s x := by
  induction s generalizing θ with
  | nil => simp [positiveBranchAngles,StrictAdmissible]
  | node u l r hl hr =>
    cases u
    simp only [positiveBranchAngles,StrictAdmissible,hl,hr]
    constructor
    · rintro ⟨h₀,ha,hb,hc,hedge,hLeft,hRight⟩
      exact ⟨h₀,by linarith,ha,hb,by linarith,by linarith,hLeft,hRight⟩
    · rintro ⟨h₀,hπ,ha,hb,hlo,hhi,hLeft,hRight⟩
      exact ⟨h₀,ha,hb,by linarith,by linarith,hLeft,hRight⟩

/-- The classical BMZ angular density is the existing BC native cell
measure. The discarded non-strict coordinate faces have zero area. -/
theorem positive_branch_angle_measure (s : Shape) (θ : ℝ) :
    (angleVolume s).restrict {x | positiveBranchAngles θ s x} = cellMeasure θ s := by
  rw [Common.Followup.cellMeasure_eq_strict]
  congr 1
  ext x
  exact positive_branch_angles_iff_strict s θ x

end WP.V5.CuspOpening
