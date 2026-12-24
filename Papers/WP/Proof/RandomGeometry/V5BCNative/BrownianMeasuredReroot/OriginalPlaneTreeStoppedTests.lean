import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTruncatedRate
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineDepth

/-! Stop each test on first reaching the lower edge of its own band. This
guarantees that all previous ancestors lie above that edge. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def layer (B : ℤ) (k : ℕ) : ℤ := B * 2 ^ k

def localTest (Q : ℤ → Forest → Prop) (b x : ℤ) (r : Forest) : Prop :=
  x ≤ 4 * b → Q x r

def stopped (Q : ℤ → Forest → Prop) (B : ℤ) (k : ℕ) (x : ℤ) (t : Forest) : Prop :=
  floorLabel t x ≤ 0 ∧ ∀ i < k,
    survives (localTest Q (layer B i)) (2 * layer B i) t x

def stoppedMass (Q : ℤ → Forest → Prop) (B : ℤ) (k n : ℕ) (x : ℤ) : ℝ :=
  restrictedTotal (stopped Q B k x) n

variable {Q : ℤ → Forest → Prop} {B x : ℤ} {k n : ℕ}

theorem layer_succ (B : ℤ) (k : ℕ) : layer B (k + 1) = 2 * layer B k := by
  unfold layer
  rw [pow_succ]
  ring

theorem layer_pos (hB : 0 < B) (k : ℕ) : 0 < layer B k := by unfold layer; positivity

theorem layer_mono (hB : 0 < B) : Monotone (layer B) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [layer_succ]
  have := layer_pos hB k
  omega

private theorem compare_mass {P R : Forest → Prop} (h : ∀ t, P t → R t) :
    restrictedTotal P n ≤ restrictedTotal R n := by
  refine Finset.sum_le_sum fun t _ => ?_
  unfold markedMass
  split
  · next hh => exact (ite_eq_left (h t hh)).symm.le
  exact marked_nonneg _ _

theorem stopped_hit (Q : ℤ → Forest → Prop) (B : ℤ) (k n : ℕ) (x : ℤ) :
    stoppedMass Q B k n x ≤ hitMass x :=
  le_trans (compare_mass fun _ h => h.1) (restricted_hit x n)

theorem stopped_drop (Q : ℤ → Forest → Prop) (B : ℤ) (k n : ℕ) (x : ℤ) :
    stoppedMass Q B (k + 1) n x ≤ stoppedMass Q B k n x :=
  compare_mass fun _ h => ⟨h.1, fun i hi => h.2 i (by omega)⟩

theorem stopped_node (hB : 0 < B) (hx : 2 * layer B k < x) {i : Fin 3} {l r : Forest}
    (h : stopped Q B (k + 1) x (.node i l r)) :
    (stopped Q B (k + 1) (offspring x i) l ∧ localTest Q (layer B k) x r) ∨
      (0 < floorLabel l (offspring x i) ∧ stopped Q B (k + 1) x r) := by
  have he (j : ℕ) (hj : j < k + 1) :
      (survives (localTest Q (layer B j)) (2 * layer B j) l (offspring x i) ∧
        localTest Q (layer B j) x r) ∨
      (0 < floorLabel l (offspring x i) ∧
        survives (localTest Q (layer B j)) (2 * layer B j) r x) := by
    have ht := h.2 j hj
    have := layer_mono hB (Nat.le_of_lt_succ hj)
    rw [survives, ite_eq_right (show ¬x ≤ 2 * layer B j by omega)] at ht
    exact ht
  rcases le_or_gt (floorLabel l (offspring x i)) 0 with hl | hl
  · have hh (j : ℕ) (hj : j < k + 1) :=
      (he j hj).resolve_right fun ht => hl.not_gt ht.1
    exact Or.inl ⟨⟨hl, fun j hj => (hh j hj).1⟩, (hh k (Nat.lt_succ_self _)).2⟩
  have hh (j : ℕ) (hj : j < k + 1) :=
    (he j hj).resolve_left fun ht => hl.not_ge (survives_floor ht.1)
  exact Or.inr ⟨hl, survives_floor (hh k (Nat.lt_succ_self _)).2, fun j hj => (hh j hj).2⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
