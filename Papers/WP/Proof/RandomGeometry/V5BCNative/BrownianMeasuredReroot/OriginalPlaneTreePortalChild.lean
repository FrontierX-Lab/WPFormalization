import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalSeed

/-! The lower subtree has a marked corner before or after the selected side branch. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}
variable {p q s u B : ℕ} {H z w : ℤ} {v : Forest}

theorem Fence.flanks (hf : Fence C a b p q)
    (ha : C.label (C.corner a) = w)
    {j k : ℕ} (hj : a ≤ j) (hj' : j ≤ b) (hk : a ≤ k) (hk' : k ≤ b)
    (he : C.corner j = C.corner k) (hz : C.label (C.corner j) < w) :
    (j < p ↔ k < p) ∧ (q < j ↔ q < k) := by
  have h₀ : C.corner j ≠ C.corner a := fun h => hz.ne (by rw [h, ha])
  have h₁ := hf.1 j k
  have h₂ := hf.1 k j
  have h₃ : j < p → q < k → False := fun h g => h₀ (hf.2 j k hj h g hk' he)
  have h₄ : k < p → q < j → False := fun h g => h₀ (he.trans (hf.2 k j hk h g hj' he.symm))
  have h₅ : p ≤ j → j ≤ q → p ≤ k ∧ k ≤ q := fun h g => h₁ h g hk hk' he
  have h₆ : p ≤ k → k ≤ q → p ≤ j ∧ j ≤ q := fun h g => h₂ h g hj hj' he.symm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hjp
    by_contra! hk'
    exact hjp.not_ge (h₆ hk' (le_of_not_gt (h₃ hjp))).1
  · intro hkp
    by_contra! hj'
    exact hkp.not_ge (h₅ hj' (le_of_not_gt (h₄ hkp))).1
  · intro hqj
    by_contra! hk'
    exact hqj.not_ge (h₆ (le_of_not_gt (fun h => h₄ h hqj)) hk').2
  · intro hqk
    by_contra! hj'
    exact hqk.not_ge (h₅ (le_of_not_gt (fun h => h₃ h hqk)) hj').2

theorem Access.wall (hx : shelf y x) (hl : clearBranch y x l)
    (hw : boundedScreen B s u H x r)
    (ht : Plain right y (inside (Shell.hit y) y (32 * y)) (offspring x i) t)
    (hp : Piece C a b (x + d) (segment right l i t r))
    (hr : Leading C E right d a b) (hy : 0 < y) (hu : (u : ℤ) = 64 * y)
    (hd : deep right z s x (segment right l i t r)) (hz : 0 ≤ z) (hzy : z ≤ y) :
    Opening C E right d s u B a b y x := by
  have hx' := hx.strip.1
  have he := hp.ends
  unfold segment at hp
  obtain ⟨p, q, h₁, h₂, h₃, hc, _, hf, hL, hR⟩ :=
    hp.child hr (by omega) (by cases right <;> exact hl.1)
  obtain ⟨hb, j, hj, hj', hjl⟩ := ht.child hc hy hu
    (hd.child (by omega) hl.1) hz hzy
  have hfl := @Fence.flanks _ _ a b p q _ hf he.1
  cases right
  · have hu' := hR.ends.1
    refine ⟨q + 1, b, x, r, hw.1, hR, ?_, fun h => (h hx).elim⟩
    refine ⟨by omega, by omega, le_rfl, ?_, ⟨j, by omega, by omega,
      show j ≤ q + 1 by omega, hjl⟩, ?_, ?_⟩
    · intro k hk _ hk'
      change k ≤ q + 1 at hk'
      by_cases hc : k < p
      · have := hL.outside hl.1 hk (by omega)
        omega
      rcases le_or_gt k q with h | h
      · exact hb k (by omega) h
      rw [show k = q + 1 by omega, hu']
      omega
    · intro m n _ _ hn hn' h hh
      rw [h, show n = b by omega, ← he.2, he.1] at hh
      omega
    · intro m n hm hm' hn hn' h hh
      have h₄ := (hfl (by omega : a ≤ m) (by omega) hn hn' h hh).2.mp (by omega)
      have h₅ : n ≠ b := by
        rintro rfl
        rw [h, ← he.2, he.1] at hh
        omega
      have h₆ : n ≠ q + 1 := by
        rintro rfl
        rw [h, hu'] at hh
        omega
      omega
  · have hu' := hL.ends
    refine ⟨a, p - 1, x, r, hw.1, hL, ?_, fun h => (h hx).elim⟩
    refine ⟨le_rfl, by omega, by omega, ?_, ⟨j, by omega, by omega,
      show p - 1 ≤ j by omega, hjl⟩, ?_, ?_⟩
    · intro k _ hk hk'
      change p - 1 ≤ k at hk'
      by_cases hc : q < k
      · have := hR.outside hl.1 (by omega) hk
        omega
      rcases le_or_gt p k with h | h
      · exact hb k h (by omega)
      rw [show k = p - 1 by omega, ← hu'.2, hu'.1]
      omega
    · intro m n hm hm' _ _ _ hh
      rw [show m = a by omega, he.1] at hh
      omega
    · intro m n hm hm' hn hn' h hh
      have h₄ := (hfl (by omega : a ≤ m) (by omega) hn hn' h hh).1.mp (by omega)
      have h₅ : n ≠ a := by
        rintro rfl
        rw [h, he.1] at hh
        omega
      have h₆ : n ≠ p - 1 := by
        rintro rfl
        rw [h, ← hu'.2, hu'.1] at hh
        omega
      omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
