import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoCone

/-! The frontier at the final height satisfies a stronger inequality than the intermediate ones. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {x b : ℤ} {t : Forest}

theorem flat_envelope {H : ℕ} (ht : Tracks c 0 (sites t x))
    (hsize : c.size = 2 * t.numNodes)
    (hroot : ∀ j < c.size, c.corner 0 = c.corner j → j = 0)
    (hs : Flat t x (x - 1) (x - H) b) (hb : 0 < b)
    (hd : floorLabel t x ≤ x - H - b) :
    ∃ p, Envelope c H (b + H) p ∧
      ∀ i ≤ p H, c.label (c.corner 0) - H - b < c.label (c.corner i) := by
  have hc : scan t x (x - 1) < x - H := by
    by_contra! h
    have := hs.floor (by omega) hb h
    omega
  have h₀ := (ht.region x).first
  let p : ℕ → ℕ := fun k => if k = 0 then 0 else front t x (x - 1) (x - k)
  have hbound (k : ℕ) (hk : k ≤ H) (i : ℕ) (hi : i ≤ p k) :
      c.label (c.corner 0) - H - b < c.label (c.corner i) := by
    by_cases he : k = 0
    · subst k
      have hp : p 0 = 0 := by simp [p]
      rw [hp] at hi
      rw [Nat.eq_zero_of_le_zero hi]
      omega
    rw [show p k = front t x (x - 1) (x - k) by simp [p, he]] at hi
    rw [h₀]
    exact flat_front_floor (ht.region (x - k)) (by omega) (by omega) (by omega)
      (by omega) hs hb (Nat.zero_le _) (by omega)
  refine ⟨p, ⟨?_, ?_⟩, hbound H le_rfl⟩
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
    have hh := hbound k hk i (by simpa [p, he] using h)
    rw [h₀] at hh
    omega
  · intro i j hi' hj' hij hv
    have hf := front_le t x (x - 1) (x - k)
    have hv' := ha i j (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) hij hv.le
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
