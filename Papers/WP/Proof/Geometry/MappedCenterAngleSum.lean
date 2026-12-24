import Papers.WP.Proof.Geometry.MappedConvexPolygonAngles

noncomputable section
open Set InnerProductGeometry
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

theorem centerMap_rotate_prev_distinct {m : ℕ} (i : Fin (m + 3)) :
    (finRotate (m + 3)).symm i ≠ i ∧
      (finRotate (m + 3)).symm i ≠ finRotate (m + 3) i := by
  have hnext (j : Fin (m + 3)) : finRotate (m + 3) j ≠ j := by
    intro he
    have hh : j + 1 = j + 0 := by simpa only [finRotate_apply, add_zero] using he
    have hone : (1 : Fin (m + 3)) = 0 := add_left_cancel hh
    have hv := congrArg Fin.val hone
    change 1 % (m + 3) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  constructor
  · intro he
    apply hnext i
    have h := (finRotate (m + 3)).apply_symm_apply i
    rwa [he] at h
  · intro he
    have h := (finRotate (m + 3)).apply_symm_apply i
    rw [he, finRotate_apply, finRotate_apply, add_assoc] at h
    have hh : i + ((1 : Fin (m + 3)) + 1) = i + 0 := by simpa only [add_zero] using h
    have hv := congrArg Fin.val (add_left_cancel hh)
    change (1 % (m + 3) + 1 % (m + 3)) % (m + 3) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < m + 3)] at hv
    change 2 % (m + 3) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-- The actual center fan's mapped Euclidean center angles total one full turn. This is
proved by the two genuine triangulations and their ordinary triangle angle sums; no winding
number, image principal-argument sorting or2π data is an input. -/
theorem centerMap_center_angle_sum_aux {m : ℕ} (p : Fin (m + 3) → ℂ)
    (hp : StrictConvexCycle p) (c : ℂ)
    (hc : ∀ i, 0 < orient (p i) (p (finRotate (m + 3) i)) c)
    (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L) :
    ∑ i, angle (L (p i - c)) (L (p (finRotate (m + 3) i) - c)) = 2 * Real.pi := by
  let ρ := finRotate (m + 3)
  let A := fun i => angle (L (p i - c)) (L (p (ρ i) - c))
  let G := fun i => angle (L (p (ρ.symm i) - p i)) (L (c - p i))
  let H := fun i => angle (L (c - p i)) (L (p (ρ i) - p i))
  have hvertex (i : Fin (m + 3)) :
      G i + H i = angle (L (p (ρ.symm i) - p i)) (L (p (ρ i) - p i)) := by
    have hprev := hc (ρ.symm i)
    rw [show finRotate (m + 3) (ρ.symm i) = i from ρ.apply_symm_apply i,
      orient_cyclic] at hprev
    have hne := centerMap_rotate_prev_distinct i
    have hcorner := hp i (ρ.symm i) hne.1 hne.2
    have he := angle_map_eq_add_of_cross_pos L hL (p (ρ i) - p i)
      (c - p i) (p (ρ.symm i) - p i) (hc i) hprev hcorner
    dsimp only [G, H]
    rw [angle_comm (L (p (ρ.symm i) - p i)) (L (c - p i)),
      angle_comm (L (c - p i)) (L (p (ρ i) - p i)),
      angle_comm (L (p (ρ.symm i) - p i)) (L (p (ρ i) - p i))]
    linarith
  have htri (i : Fin (m + 3)) : A i + H i + G (ρ i) = Real.pi := by
    have hne : c ≠ p i := by
      intro he
      have h := hc i
      rw [he] at h
      simp [orient] at h
    have h := centerMap_triangle_angles L hL c (p i) (p (ρ i)) hne
    dsimp only [A, H, G]
    rw [ρ.symm_apply_apply, angle_comm (L (p i - p (ρ i))) (L (c - p (ρ i)))]
    exact h
  have htotal : (∑ i, (A i + H i + G (ρ i))) = ((m + 3 : ℕ) : ℝ) * Real.pi := by
    simp_rw [htri]
    simp
  have hperm : (∑ i, G (ρ i)) = ∑ i, G i := Equiv.sum_comp ρ G
  have hpoly : (∑ i, (G i + H i)) = ((m + 1 : ℕ) : ℝ) * Real.pi := by
    simp_rw [hvertex]
    exact centerMap_polygon_angles p hp L hL
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hperm] at htotal
  rw [Finset.sum_add_distrib] at hpoly
  change (∑ i, A i) = _
  push_cast at htotal hpoly
  linarith

theorem centerMap_center_angle_sum {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℂ)
    (hp : StrictConvexCycle p) (c : ℂ)
    (hc : ∀ i, 0 < orient (p i) (p (finRotate n i)) c)
    (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L) :
    ∑ i, angle (L (p i - c)) (L (p (finRotate n i) - c)) = 2 * Real.pi := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 3 := by omega
  clear hm
  subst n
  exact centerMap_center_angle_sum_aux p hp c hc L hL

end WP.Geometry.HyperbolicGaussBonnet
