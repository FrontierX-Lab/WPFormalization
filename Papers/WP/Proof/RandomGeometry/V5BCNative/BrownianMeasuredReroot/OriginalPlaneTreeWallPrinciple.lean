import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallTransfer

/-! Maximum principle for the discounted walk on labels. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def transfer (h : ℤ) (f : ℤ → ℝ) (x : ℤ) :=
  keep h * (∑ i : Fin 3, f (offspring x i)) * keep h / 12

theorem transfer_compare {h l r : ℤ} (hh : 1024 ≤ h) (f g : ℤ → ℝ)
    (hl : f l ≤ g l) (hr : f r ≤ g r)
    (hstep : ∀ x : ℤ, l < x → x < r →
      f x - g x ≤ transfer h f x - transfer h g x)
    {x : ℤ} (hx : l ≤ x) (hx' : x ≤ r) : f x ≤ g x := by
  let a := fun y => f y - g y
  let s := Finset.Icc l r
  have hs : x ∈ s := Finset.mem_Icc.mpr ⟨hx, hx'⟩
  obtain ⟨y, hy, he⟩ := Finset.exists_max_image s a ⟨x, hs⟩
  have ha := he x hs
  by_contra! hc
  have hp : 0 < a y := (sub_pos.mpr hc).trans_le ha
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_Icc.mp hy
  have h₁ : l < y := lt_of_le_of_ne hy₁ fun h => (sub_pos.mp hp).not_ge (h ▸ hl)
  have h₂ : y < r := lt_of_le_of_ne hy₂ fun h => (sub_pos.mp hp).not_ge (h ▸ hr)
  have hv (i : Fin 3) : a (offspring y i) ≤ a y := by
    exact he _ (Finset.mem_Icc.mpr (by unfold offspring; omega))
  have hw : (∑ i, a (offspring y i)) ≤ 3 * a y := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i
  have hk := keep_bounds hh
  have hk₂ : keep h ^ 2 < 4 := by nlinarith only [hk.1, hk.2]
  have ht := mul_le_mul_of_nonneg_left hw (sq_nonneg (keep h))
  have hg := mul_lt_mul_of_pos_right hk₂ hp
  simp only [a, Finset.sum_sub_distrib] at ht hg
  have hu := hstep y h₁ h₂
  unfold transfer at hu
  linarith only [hu, ht, hg]

theorem transfer_mul (h : ℤ) (f : ℤ → ℝ) (b : ℝ) (x : ℤ) :
    transfer h (fun y => b * f y) x = b * transfer h f x := by
  rw [transfer, transfer, ← Finset.mul_sum]
  ring

theorem keep_sq {h : ℤ} (hh : 1024 ≤ h) :
    4 - 16384 / (h : ℝ) ^ 2 ≤ keep h ^ 2 ∧ keep h ^ 2 ≤ 4 := by
  have hk := keep_bounds hh
  refine ⟨?_, by nlinarith only [hk.1, hk.2]⟩
  unfold keep
  simp only [div_eq_mul_inv]
  linarith only [sq_nonneg (((h : ℝ) ^ 2)⁻¹)]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
