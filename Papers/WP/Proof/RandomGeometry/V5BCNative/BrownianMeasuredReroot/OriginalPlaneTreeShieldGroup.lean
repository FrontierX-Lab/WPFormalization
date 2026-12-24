import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldAdd

/-! Prescribe a list of levels that covers every admissible starting label.
A crossing of one group costs at least half of the width parameter. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def stripHeight (K R : ℕ) : ℤ := 16 * K * R

def groupSize (K : ℕ) : ℕ := 64 * K + 1

def stripLevel (K R i : ℕ) : ℤ :=
  min (stripHeight K R) (-3 * stripHeight K R + ((i : ℤ) + 1) * R)

theorem stripLevel_legal (K R i : ℕ) :
    -3 * stripHeight K R ≤ stripLevel K R i ∧ stripLevel K R i ≤ stripHeight K R := by
  unfold stripLevel
  have h : 0 ≤ stripHeight K R := by unfold stripHeight; positivity
  exact ⟨le_min (by omega) (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩

variable {K R : ℕ}

theorem stripLevel_cover (hR : 0 < R) {x : ℤ}
    (hx : -3 * stripHeight K R ≤ x) (hx' : x ≤ stripHeight K R) :
    ∃ i < groupSize K, stripLevel K R i - 2 * (R : ℤ) ≤ x - (R / 2 : ℕ) ∧
      min (stripHeight K R) (x + (R / 2 : ℕ)) ≤ stripLevel K R i := by
  let y := x + (R / 2 : ℕ) + 3 * stripHeight K R
  let i := y / R
  have hy : 0 ≤ y := by unfold y; omega
  have hi : 0 ≤ i := Int.ediv_nonneg hy (by omega)
  have h₀ : i * R ≤ y := Int.ediv_mul_le _ (by omega)
  have h₁ : y < (i + 1) * R := by
    rw [add_mul, one_mul]
    have h := Int.emod_lt_of_pos y (show 0 < (R : ℤ) by omega)
    have h' := Int.emod_add_mul_ediv y R
    rw [mul_comm] at h'
    unfold i
    omega
  have hit : i < (64 * K + 1 : ℤ) := by
    by_contra! hn
    have h₂ := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg R)
    unfold y at h₀
    unfold stripHeight at h₀ hx'
    linarith only [h₂, h₀, hx', (show ((R / 2 : ℕ) : ℤ) < R by omega)]
  refine ⟨i.toNat, by unfold groupSize; omega, ?_, ?_⟩
  · rw [stripLevel, Int.toNat_of_nonneg hi]
    have ht := min_le_right (stripHeight K R) (-3 * stripHeight K R + (i + 1) * R)
    unfold y at h₀
    linarith only [ht, h₀, (show 2 * ((R / 2 : ℕ) : ℤ) ≤ R by omega)]
  rw [stripLevel, Int.toNat_of_nonneg hi]
  unfold y at h₁
  exact min_le_min_left _ (by omega)

def wallPattern (K R G : ℕ) : List ℤ :=
  (List.range (G * groupSize K)).map fun i => stripLevel K R (i % groupSize K)

theorem wallPattern_legal (K R G : ℕ) :
    ∀ p ∈ wallPattern K R G, -3 * stripHeight K R ≤ p ∧ p ≤ stripHeight K R := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact stripLevel_legal _ _ _

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b u v : ℕ}

theorem shield_of_group (hR : 0 < R)
    (h : ∀ i < groupSize K, Shield c E a b u v
      (stripLevel K R i - 2 * R) (stripLevel K R i) R) :
    Shield c E a b u v (-3 * stripHeight K R) (stripHeight K R) (R / 2) := by
  apply shield_of_bands
  intro x hx hx'
  obtain ⟨i, hi, hl, hu⟩ := stripLevel_cover hR hx hx'
  exact ⟨_, hl, hu, h i hi⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
