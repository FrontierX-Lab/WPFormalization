import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReverseClip

/-! Removing the discarded descendants preserves the requested vertex,
and splits the depth into the depth of its descendants and that of the
remaining tree. The two trees determine the input without multiplicity. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem limb_floor {t : Forest} {x s k : ℤ} (hs : k ≤ s) (hk : scan t x s < k) :
    floorLabel t x =
      min (floorLabel (replaceLimb t x s k .nil) x) (floorLabel (limb t x s k) k) ∧
      floorLabel (replaceLimb t x s k .nil) x ≤ k := by
  induction t generalizing x s with
  | nil => rw [scan] at hk; omega
  | node i l r ih₁ ih₂ =>
    rw [scan_node] at hk
    rw [replaceLimb, limb]
    by_cases h : k ≤ next l (offspring x i) s
    · obtain ⟨ha, hb⟩ := ih₂ h hk
      rw [ite_eq_left h, ite_eq_left h, floorLabel, floorLabel, ha]
      omega
    rw [ite_eq_right h, ite_eq_right h]
    split
    next hy =>
      simp only [next, ite_eq_left hy] at h
      have he : k = offspring x i := by omega
      rw [floorLabel, floorLabel, floorLabel, he]
      have := floor_le l (offspring x i)
      omega
    next hy =>
      simp only [next, ite_eq_right hy, not_le] at h
      obtain ⟨ha, hb⟩ := ih₁ hs h
      rw [floorLabel, floorLabel, ha]
      omega

def clip (x s k : ℤ) (t : Forest) :=
  (replaceLimb t x s k .nil, limb t x s k)

theorem clip_inj (x s k : ℤ) : Function.Injective (clip x s k) := by
  have h : Function.LeftInverse
      (fun p : Forest × Forest => replaceLimb p.1 x s k p.2) (clip x s k) :=
    fun _ => replace_twice _ _ _ _ _
  exact h.injective

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
