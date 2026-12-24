import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallAttach

/-! Uniform costs for the free layers and a prescribed layer. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def spare (K R : ℕ) (x : ℤ) (t : Forest) := band K R < floorLabel t x

def keep (h : ℤ) := 2 - 4096 / (h : ℝ) ^ 2

def rate (h : ℤ) := 1 / (400000 * (h : ℝ) ^ 2)

variable {K R : ℕ} {x p : ℤ}

theorem band_large (hK : 10 ^ 100 ≤ K) (hR : 0 < R) : 1024 ≤ band K R := by
  have h : 64 ≤ (K : ℤ) := by omega
  have h' : 1 ≤ (R : ℤ) := by omega
  unfold band
  nlinarith

theorem keep_bounds {h : ℤ} (hh : 1024 ≤ h) : 1 ≤ keep h ∧ keep h < 2 := by
  have h' : (1024 : ℝ) ≤ h := by exact_mod_cast hh
  have : (0 : ℝ) < h := by linarith only [h']
  have hv : (4096 : ℝ) / (h : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith)
  exact ⟨by unfold keep; linarith, sub_lt_self _ (by positivity)⟩

private theorem keep_floor {h y : ℤ} (hh : 1024 ≤ h) (hy : h ≤ 32 * (x - y)) :
    keep h ≤ amount (fun t => y < floorLabel t x) := by
  have h₀ : 0 < x - y := by omega
  have h₁ : (0 : ℝ) < x - y := sub_pos.mpr (by exact_mod_cast (sub_pos.mp h₀))
  have h₂ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have h₃ : (h : ℝ) ≤ 32 * (x - y : ℝ) := by exact_mod_cast hy
  rw [amount_floor, keep, ← sub_le_sub_iff_left (2 : ℝ), sub_sub_cancel, ← hitMass,
    hit_formula h₀.le]
  push_cast
  field_simp
  nlinarith [pow_le_pow_left₀ h₂.le h₃ 2]

theorem keep_safe (hh : 1024 ≤ band K R) (hx : -((K : ℤ) * R / 2) < x) :
    keep (band K R) ≤ amount (safe K R x) := by
  exact keep_floor hh (by unfold band; rw [mul_assoc]; omega)

theorem keep_spare (hh : 1024 ≤ band K R) (hx : 3 * band K R < x) :
    keep (band K R) ≤ amount (spare K R x) :=
  keep_floor hh (by omega)

theorem spare_safe {t : Forest} (h : spare K R x t) : safe K R x t := by
  unfold spare band at h
  unfold safe
  have : (0 : ℤ) ≤ 16 * K * R := by positivity
  have hv : (0 : ℤ) ≤ K * R := by positivity
  exact lt_of_le_of_lt (by omega) h

theorem spare_not_wall (hp : legal K R p) (x : ℤ) (t : Forest) (h : spare K R x t) :
    ¬wall K R (x - p) t := by
  intro hw
  have hh := hw.2.2.2.1
  have hl := floor_shift t 0 x
  rw [zero_add] at hl
  unfold spare at h
  exact (by have := hp.2; omega)

theorem rate_wall (hK : 10 ^ 100 ≤ K) (hR : 0 < R)
    (hx : 3 * band K R < x ∧ x < 5 * band K R) (hp : legal K R p) :
    rate (band K R) ≤ amount (wall K R (x - p)) := by
  have hv : band K R ≤ x - p ∧ x - p ≤ 10 * band K R :=
    by unfold legal at hp; omega
  obtain ⟨F, hf, h₁⟩ := wall_mass hK hR hv.1
    (show x - p ≤ 160 * (K : ℤ) * R by unfold band at hv; linarith only [hv.2])
  refine le_trans ?_ (h₁.trans (amount_finite F hf))
  have he : (height K R : ℝ) = 20 * (band K R : ℝ) := by
    unfold height band
    push_cast
    ring
  rw [rate, he]
  exact le_of_eq (by ring_nf)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
