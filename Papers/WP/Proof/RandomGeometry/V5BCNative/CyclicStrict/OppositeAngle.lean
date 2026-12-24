import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.All

/-! Literal incoming-side opposite angles, and removal of only the incoming
boundary restriction from the actual strict angle-tree cell. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

/-- The opposite angle at the vertex next to the actual incoming leaf.
A folded leaf has opposite angle zero. -/
def rootOpposite (s : Shape) (x : Coordinates s) : ℝ :=
  match s with
  | .nil => 0
  | .node () l r => Real.pi - (firstAngles l r x).1 - (firstAngles l r x).2

@[simp] theorem rootOpposite_nil (x : Coordinates .nil) : rootOpposite .nil x = 0 := rfl
@[simp] theorem rootOpposite_node (l r : Shape) (x : Coordinates (.node () l r)) :
    rootOpposite (.node () l r) x = Real.pi - (firstAngles l r x).1 - (firstAngles l r x).2 := rfl

theorem strict_root_iff (s : Shape) (θ : ℝ) (x : Coordinates s) :
    StrictAdmissible θ s x ↔
      0 ≤ θ ∧ θ < Real.pi ∧ StrictAdmissible 0 s x ∧ θ + rootOpposite s x < Real.pi := by
  cases s with
  | nil =>
    have hp := Real.pi_pos
    have h0 : (0 : ℝ) ≤ 0 := le_rfl
    simp only [StrictAdmissible,rootOpposite_nil,add_zero]
    tauto
  | node u l r =>
    cases u
    dsimp [StrictAdmissible,rootOpposite]
    constructor
    · rintro ⟨h0,hπ,ha,hb,hθ,hS,hL,hR⟩
      exact ⟨h0,hπ,⟨le_rfl,Real.pi_pos,ha,hb,by linarith,hS,hL,hR⟩,by linarith⟩
    · rintro ⟨h0,hπ,⟨_,_,ha,hb,_,hS,hL,hR⟩,hθ⟩
      exact ⟨h0,hπ,ha,hb,by linarith,hS,hL,hR⟩

theorem strict_free (s : Shape) (θ : ℝ) (x : Coordinates s)
    (h : StrictAdmissible θ s x) : StrictAdmissible 0 s x :=
  (strict_root_iff s θ x).mp h |>.2.2.1

theorem strict_root_sum (s : Shape) (θ : ℝ) (x : Coordinates s)
    (h : StrictAdmissible θ s x) : θ + rootOpposite s x < Real.pi :=
  (strict_root_iff s θ x).mp h |>.2.2.2

theorem free_rootOpposite_nonneg (s : Shape) (x : Coordinates s)
    (h : StrictAdmissible 0 s x) : 0 ≤ rootOpposite s x := by
  cases s with
  | nil => exact le_rfl
  | node u l r =>
    cases u
    have hS := h.2.2.2.2.2.1
    dsimp [rootOpposite]
    linarith

theorem free_rootOpposite_lt_pi (s : Shape) (x : Coordinates s)
    (h : StrictAdmissible 0 s x) : rootOpposite s x < Real.pi := by
  simpa only [zero_add] using strict_root_sum s 0 x h

end WP.V5.Brownian.BC.CyclicReroot
