import Mathlib

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

lemma critical_outer_power_identity (C ε : ℝ) (h : ℕ) (hε : 0 < ε) :
    C^h*Real.rpow ε ((h:ℝ)/2-1) = (C*Real.sqrt ε)^h/ε := by
  have hs : Real.sqrt ε^h = ε^((h:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hε.le]
    congr 1
    ring
  rw [mul_pow,hs]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub hε,Real.rpow_one]
  ring

lemma critical_outer_uniform_vanishing (C ε₀ : ℝ) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (hq : C*Real.sqrt ε₀ < 1) :
    ∀ ζ : ℝ, 0 < ζ → ∃ H : ℕ, 16 ≤ H ∧ ∀ h : ℕ, H ≤ h →
      ∀ ε ∈ Ioc (0:ℝ) ε₀,
        2*Real.pi*Real.sqrt (h:ℝ)*C^h*Real.rpow ε ((h:ℝ)/2-1) ≤ ζ := by
  let q : ℝ := C*Real.sqrt ε₀
  have hq0 : 0 < q := mul_pos hC (Real.sqrt_pos.mpr hε₀)
  have hq1 : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos hq0]
  have hs : Summable (fun h : ℕ => (h:ℝ)*q^h) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq1
  have hl : Tendsto (fun h : ℕ => (2*Real.pi/ε₀)*((h:ℝ)*q^h)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hs.tendsto_atTop_zero
  intro ζ hζ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (eventually_lt_nhds hζ))
  refine ⟨max 16 N,le_max_left _ _,?_⟩
  intro h hh ε hε
  have hh16 : 16 ≤ h := (le_max_left _ _).trans hh
  have hhR : (16:ℝ) ≤ h := by exact_mod_cast hh16
  have hsp : Real.sqrt (h:ℝ) ≤ h := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) h),Real.sqrt_nonneg (h:ℝ)]
  have hr : 0 ≤ (h:ℝ)/2-1 := by linarith
  have hpow : Real.rpow ε ((h:ℝ)/2-1) ≤ Real.rpow ε₀ ((h:ℝ)/2-1) :=
    Real.rpow_le_rpow hε.1.le hε.2 hr
  calc
    _ ≤ 2*Real.pi*(h:ℝ)*C^h*Real.rpow ε₀ ((h:ℝ)/2-1) := by
      gcongr
      exact Real.rpow_nonneg hε.1.le _
    _ = (2*Real.pi/ε₀)*((h:ℝ)*q^h) := by
      rw [mul_assoc (2*Real.pi*(h:ℝ)) (C^h),critical_outer_power_identity C ε₀ h hε₀]
      dsimp [q]
      ring
    _ ≤ ζ := (hN h ((le_max_right _ _).trans hh)).le

end WP.Analysis.V5
