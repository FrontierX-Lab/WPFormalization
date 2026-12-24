import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepReach

/-! Root rotation by one contour corner. The old parent becomes
the last child of the new root. A full turn restores the ordered tree. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def concatRoot : Forest → Forest → Forest
  | .nil, v => v
  | .node i l r, v => .node i l (concatRoot r v)

theorem concatRoot_nil (u : Forest) : concatRoot u .nil = u := by
  induction u with
  | nil => rfl
  | node i l r _ ih => rw [concatRoot, ih]

theorem concatRoot_assoc (u v w : Forest) :
    concatRoot (concatRoot u v) w = concatRoot u (concatRoot v w) := by
  induction u with
  | nil => rfl
  | node i l r _ ih => rw [concatRoot, concatRoot, concatRoot, ih]

theorem concatRoot_graft (u : Forest) (i : Fin 3) (t r : Forest) :
    concatRoot u (.node i t r) = graft u i t r := by
  induction u with
  | nil => rfl
  | node j l u _ ih => rw [concatRoot, graft, ih]

def backStep (i : Fin 3) : Fin 3 := ⟨2 - i.val, by omega⟩

theorem backStep_back (i : Fin 3) : backStep (backStep i) = i := by
  ext
  simp only [backStep]
  omega

theorem offspring_back (x : ℤ) (i : Fin 3) : offspring (offspring x i) (backStep i) = x := by
  simp only [offspring, backStep]
  omega

def turnRoot : Forest → Forest
  | .nil => .nil
  | .node i l r => concatRoot l (.node (backStep i) r .nil)

theorem turnRoot_size (t : Forest) : (turnRoot t).numNodes = t.numNodes := by
  cases t with
  | nil => rfl
  | node i l r => rw [turnRoot, concatRoot_graft, graft_size, BinaryTree.numNodes,
      BinaryTree.numNodes]

theorem turns_size (k : ℕ) (t : Forest) : (turnRoot^[k] t).numNodes = t.numNodes := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', turnRoot_size, ih]

theorem turns_concat (u v : Forest) :
    turnRoot^[2 * u.numNodes] (concatRoot u v) = concatRoot v u := by
  induction u generalizing v with
  | nil => exact (concatRoot_nil v).symm
  | node i l r hl hr =>
    rw [show 2 * (BinaryTree.node i l r).numNodes =
      2 * r.numNodes + 1 + (2 * l.numNodes + 1) by rw [BinaryTree.numNodes]; omega,
      Function.iterate_add_apply, Function.iterate_succ_apply turnRoot (2 * l.numNodes),
      concatRoot, turnRoot, hl,
      concatRoot, concatRoot, Function.iterate_succ_apply, turnRoot, backStep_back,
      concatRoot_assoc, hr, concatRoot_assoc, concatRoot, concatRoot]

theorem full_turn (t : Forest) : turnRoot^[2 * t.numNodes] t = t := by
  simpa only [concatRoot_nil, concatRoot] using turns_concat t .nil

theorem turnRoot_inj : Function.Injective turnRoot := by
  intro t u h
  have he := congrArg BinaryTree.numNodes h
  rw [turnRoot_size, turnRoot_size] at he
  have ht := full_turn t
  have hu := full_turn u
  rw [he] at ht
  cases hu' : 2 * u.numNodes with
  | zero =>
    have hzero (v : Forest) (hv : v.numNodes = 0) : v = .nil := by
      cases v with
      | nil => rfl
      | node i l r => rw [BinaryTree.numNodes] at hv; omega
    exact (hzero t (by omega)).trans (hzero u (by omega)).symm
  | succ k =>
    rw [hu', Function.iterate_succ_apply, h] at ht
    rw [hu', Function.iterate_succ_apply] at hu
    exact ht.symm.trans hu

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
