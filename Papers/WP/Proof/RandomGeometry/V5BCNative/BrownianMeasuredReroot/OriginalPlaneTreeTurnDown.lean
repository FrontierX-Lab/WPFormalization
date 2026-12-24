import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnFork

/-! Translate the label origin to the target and the corner origin to
the start. This preserves the oriented graph and every downward walk. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility
variable {V : Type} {c : CyclicLabelledContour V} {A N : ℕ} {x z : ℤ}
  {u : Forest} {v : V}

def rolled (c : CyclicLabelledContour V) (A : ℕ) (ha : A ≤ c.size) :
    CyclicLabelledContour V where
  size := c.size
  size_pos := c.size_pos
  corner i := c.corner (A + i)
  periodic i := by dsimp only; rw [← Nat.add_assoc, c.periodic]
  visits v := by
    obtain ⟨k, rfl⟩ := c.visits v
    exact ⟨k + c.size - A, by dsimp only; rw [Nat.add_sub_of_le (by omega), c.periodic]⟩
  label := c.label
  label_step i := by rw [← Nat.add_assoc]; exact c.label_step _
  minimum := c.minimum
  minimum_le := c.minimum_le
  minimum_attained := c.minimum_attained

theorem down_rolled (ha : A ≤ c.size) (x : ℤ) {v w : Option V} (h : c.Down v w) :
    (rolled (shifted c x) A ha).Down v w := by
  cases v with
  | none => exact False.elim h
  | some v =>
    cases w with
    | none =>
      change c.label v = c.minimum at h
      change c.label v + x = c.minimum + x
      rw [h]
    | some w =>
      obtain ⟨i, j, hi, hj, hij, he, ht⟩ := h
      refine ⟨i + c.size - A, j + c.size - A, ?_, ?_, by omega, ?_, ?_⟩
      · change c.corner (A + _) = _
        rw [Nat.add_sub_of_le (by omega), c.periodic, hi]
      · change c.corner (A + _) = _
        rw [Nat.add_sub_of_le (by omega), c.periodic, hj]
      · change c.label w + x + 1 = c.label v + x
        omega
      intro k hk hk'
      change c.label v + x ≤ c.label (c.corner (A + k)) + x
      have h₁ := ht (A + k - c.size) (by omega) (by omega)
      rw [← c.periodic (A + k - c.size), Nat.sub_add_cancel (by omega)] at h₁
      exact add_le_add_left h₁ x

theorem Forward.level (h : Forward c N v) : c.label v = c.label (c.corner 0) - N := by
  obtain ⟨s, t, hs, h₀, ht⟩ := h
  have hh := hs.label (le_refl N)
  rwa [(hs.1 N le_rfl).2.2, ht, h₀] at hh

theorem Forward.repeated (h : Forward c N v) (hz : c.label v = 0)
    (hu : Tracks c 0 (sites u x)) (he : 2 * u.numNodes = c.size)
    {i k j : ℕ} (hi : c.corner i = v) (hj : c.corner j = v) (hk : i ≤ k) (hk' : k ≤ j)
    (hj' : j ≤ c.size) (hl : c.label (c.corner k) ≤ -z) :
    ∃ q, Impact c c.size 0 c.size 0 u x 0 z q := by
  obtain ⟨s, t, hs, h₀, ht⟩ := h
  have hd := hu.region (x - 1)
  rw [Nat.zero_add, he] at hd
  have hr : c.label (c.corner 0) = x := (AtSite.root 0 u x).label hu
  have h₁ : c.corner 0 = c.corner (t 0) :=
    (congrArg c.corner h₀.symm).trans (hs.1 0 (Nat.zero_le _)).2.2
  have h₂ : t N < (sites u x).length := by
    rw [sites_size, he]
    exact Nat.lt_succ_of_le (hs.1 N le_rfl).2.1
  have h₃ (a : ℕ) (ha : a ≤ c.size) (hv : c.corner a = v) :
      AtSite 0 u x a (sites u x)[t N] := by
    have ha' : a < (sites u x).length := by rw [sites_size, he]; omega
    exact ⟨a, ha', (Nat.zero_add _).symm,
      (hu a ha').2 _ h₂ (by rw [Nat.zero_add, Nat.zero_add, hv, ht])⟩
  refine ⟨_, ⟨le_rfl, x - 1, N, s, t, by omega, hd, ?_, ?_, h₃ _ (hs.1 N le_rfl).2.1 ht⟩,
    i, k, j, hk, hk', h₃ _ (by omega) hi, h₃ _ hj' hj, hl⟩
  · refine ⟨hs, fun a ha =>
      ⟨Nat.zero_le _, (hs.1 a ha).1, Nat.zero_le _, (hs.1 a ha).2.1⟩, ?_, ?_⟩
    · rw [(hs.1 N le_rfl).2.2, ht, hz]
    rw [h₀, hr]
    omega
  exact Or.inr ⟨rfl, AtSite.of_root hu (Nat.zero_le _)
    (by rw [Nat.zero_add, he]; exact (hs.1 0 (Nat.zero_le _)).2.1) h₁⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
