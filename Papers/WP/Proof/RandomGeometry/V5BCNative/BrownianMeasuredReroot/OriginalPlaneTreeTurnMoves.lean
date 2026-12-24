import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnImpact

/-! Transport an occurrence of a distinguished branch through the
ordered context above it. The high vertex stays in the complementary
forest at each descent. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {d z x g : ℤ} {u l r : Forest} {i : Fin 3}

theorem someTurn.prepend {P : Forest → Prop} {n k m : ℕ}
    (h : someTurn P n (turnRoot^[k] u)) (hm : n + k ≤ m) : someTurn P m u := by
  obtain ⟨j, hj, hp⟩ := h
  exact ⟨j + k, by omega, by rwa [Function.iterate_add_apply]⟩

theorem turn_skip (i : Fin 3) (l r w : Forest) :
    turnRoot^[2 * l.numNodes + 2] (concatRoot (.node i l r) w) =
      concatRoot r (concatRoot w (.node i l .nil)) := by
  rw [Function.iterate_succ_apply, concatRoot, turnRoot, Function.iterate_succ_apply',
    turns_concat, concatRoot, concatRoot, turnRoot, backStep_back, concatRoot_assoc]

def exposed (d z : ℤ) (u : Forest) (x : ℤ) : Prop :=
  ∀ w : Forest, 3 * d ≤ roof w x →
    someTurn (forkEvent d z) (2 * u.numNodes) (concatRoot u w)

theorem exposed.left (h : exposed d z l (offspring x i)) :
    exposed d z (.node i l r) x := by
  intro w hw
  refine someTurn.prepend (k := 1) (n := 2 * l.numNodes) ?_ (by rw [BinaryTree.numNodes]; omega)
  rw [Function.iterate_one, concatRoot, turnRoot]
  apply h
  rw [roof_node, offspring_back, roof_concat]
  omega

theorem exposed.right (h : exposed d z r x) :
    exposed d z (.node i l r) x := by
  intro w hw
  refine someTurn.prepend (k := 2 * l.numNodes + 2) (n := 2 * r.numNodes) ?_
    (by rw [BinaryTree.numNodes]; omega)
  rw [turn_skip]
  apply h
  rw [roof_concat]
  omega

def counted (d z : ℤ) (u : Forest) (x g : ℤ) : Prop :=
  x < 2 * d ∧ 0 < tally (2 * d) (fun t => floorLabel t z ≤ 0) u x g

theorem tally_anti (U : ℤ) (P : Forest → Prop) (u : Forest) (x : ℤ)
    {g g' : ℤ} (h : g ≤ g') : tally U P u x g' ≤ tally U P u x g := by
  classical
  induction u generalizing x g g' with
  | nil => rw [tally, tally]
  | node i l r hl hr =>
    rw [tally, tally]
    split
    · refine Nat.add_le_add (hl _ ?_) ?_
      · unfold childGap offspring
        omega
      by_cases hv : openChild x g' i l
      · have hu : openChild x g i l := fun hh => hv (hh.trans h)
        rw [ite_eq_left hv, ite_eq_left hu]
        exact hr x h
      rw [ite_eq_right hv]
      exact Nat.zero_le _
    exact le_rfl

theorem counted.left (h : counted d z l (offspring x i) (childGap g i)) (hx : 0 < x) :
    counted d z (.node i l r) x g ∨ exposed d z (.node i l r) x := by
  classical
  obtain ⟨hy, hv⟩ := h
  rcases lt_or_ge x (2 * d) with h' | h'
  · refine Or.inl ⟨h', ?_⟩
    rw [tally, ite_eq_left (And.intro hx h')]
    omega
  have hi : i = 0 := by unfold offspring at hy; omega
  have hx' : x = 2 * d := by unfold offspring at hy; omega
  have hy' : offspring x i = 2 * d - 1 := by unfold offspring; omega
  refine Or.inr ?_
  intro w hw
  refine ⟨0, by rw [BinaryTree.numNodes]; omega, ?_⟩
  rw [Function.iterate_zero_apply, concatRoot, forkEvent]
  refine ⟨hi, ?_, ?_⟩
  · rw [hy'] at hv
    exact hv.trans_le (tally_anti _ _ _ _ (le_max_left _ _))
  rw [roof_concat]
  have hh := roof_shift w 0 x
  rw [zero_add] at hh
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
