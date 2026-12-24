import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeData

/-! A sequence of frontiers bounding all descending paths, expressed
only in terms of the cyclic contour, its labels and its corner fibres. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {x b : ℤ} {t : Forest}

def Envelope (c : CyclicLabelledContour V) (H : ℕ) (b : ℤ) (p : ℕ → ℕ) : Prop :=
  (∀ k < H, p k < p (k + 1)) ∧
    ∀ k ≤ H, p k < c.size ∧ c.label (c.corner (p k)) = c.label (c.corner 0) - k ∧
      (∀ i ≤ p k, c.label (c.corner 0) - k - b < c.label (c.corner i)) ∧
      ∀ i j, i ≤ p k → j < c.size → c.corner i = c.corner j →
        c.label (c.corner i) = c.label (c.corner 0) - k → j ≤ p k

theorem Tracks.single_root {i : Fin 3}
    (ht : Tracks c 0 (sites (.node i t .nil) x)) {j : ℕ}
    (hj : j < 2 * (BinaryTree.node i t .nil).numNodes)
    (hc : c.corner 0 = c.corner j) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    have hs := ht.eq (le_refl 0) (by rw [sites_size]; omega)
      (Nat.zero_le (j + 1)) (by rw [sites_size]; omega) hc
    simp only [Nat.sub_zero, sites_first] at hs
    simp only [BinaryTree.numNodes] at hj
    simp only [sites, List.getElem_cons_succ] at hs
    rw [List.getElem_append_left (by rw [List.length_map, sites_size]; omega),
      List.getElem_map] at hs
    simp [leftSite, relabel] at hs

theorem Tracks.envelope {H : ℕ} (ht : Tracks c 0 (sites t x))
    (hsize : c.size = 2 * t.numNodes)
    (hroot : ∀ j < c.size, c.corner 0 = c.corner j → j = 0)
    (hs : smoothScan t x (x - 1) (x - H) b) (hb : 0 < b)
    (hd : floorLabel t x ≤ x - H - b) : ∃ p, Envelope c H b p := by
  have hc : scan t x (x - 1) < x - H := by
    by_contra! h
    have := hs.floor (by omega) hb h
    omega
  have h₀ := (ht.region x).first
  let p : ℕ → ℕ := fun k => if k = 0 then 0 else front t x (x - 1) (x - k)
  refine ⟨p, ?_, ?_⟩
  · intro k hk
    by_cases he : k = 0
    · rw [show p k = 0 by simp [p, he], show p (k + 1) =
        front t x (x - 1) (x - (k + 1 : ℕ)) by simp [p]]
      exact front_pos (by omega) (by omega)
    · simp only [p, ite_eq_right he, Nat.succ_ne_zero, ↓reduceIte]
      exact front_lt (by omega) (by omega) (by omega)
  intro k hk
  by_cases he : k = 0
  · subst k
    have hp : p 0 = 0 := by simp [p]
    rw [hp]
    refine ⟨c.size_pos, by simp, ?_, ?_⟩
    · intro j hj
      rw [Nat.eq_zero_of_le_zero hj]
      omega
    · intro i j hi hj hij _
      rw [Nat.eq_zero_of_le_zero hi] at hij
      exact (hroot _ hj hij).le
  have hu := ht.region (x - k)
  have hi : scan t x (x - 1) < x - k := by omega
  have hj : x - (k : ℤ) ≤ x - 1 := by omega
  obtain ⟨hl, ha⟩ := hu.front (by omega) hi hj
  simp only [Nat.zero_add] at hl ha
  rw [show p k = front t x (x - 1) (x - k) by simp [p, he], h₀]
  refine ⟨?_, hl, ?_, ?_⟩
  · have hf := front_le t x (x - 1) (x - k)
    have he' := hu.last
    rw [Nat.zero_add] at he'
    by_contra! hn
    have hq : front t x (x - 1) (x - k) = 2 * t.numNodes := by omega
    rw [hq, he'] at hl
    omega
  · intro i h
    exact hu.front_floor (by omega) hi hj (by omega) hs hb (Nat.zero_le i) (by omega)
  · intro i j hi' hj' hij hv
    have hf := front_le t x (x - 1) (x - k)
    have hv' := ha i j (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) hij hv.le
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
