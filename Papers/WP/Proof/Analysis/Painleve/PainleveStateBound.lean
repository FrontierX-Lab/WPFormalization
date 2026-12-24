import Papers.WP.Proof.Analysis.Painleve.PainleveLineEnergy

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Metric
open scoped NNReal

def baseLimit (T : ℝ≥0) (z₀ d : ℂ) : ℝ≥0 := ‖z₀‖₊+T*‖d‖₊
def energyLimit (A T : ℝ≥0) (z₀ d : ℂ) (w₀ : ℂ × ℂ) : ℝ≥0 :=
  ‖stateEnergy z₀ w₀‖₊+12*A*‖d‖₊*T
def slopeLimit (A T : ℝ≥0) (z₀ d : ℂ) (w₀ : ℂ × ℂ) : ℝ≥0 :=
  energyLimit A T z₀ d w₀+4*A^3+12*baseLimit T z₀ d*A

/-- An explicit state truncation radius derived from the original PI energy. -/
def stateRadius (A T : ℝ≥0) (z₀ d : ℂ) (w₀ : ℂ × ℂ) : ℝ≥0 :=
  2+A+slopeLimit A T z₀ d w₀+‖w₀‖₊

theorem initial_lt_stateRadius (A T : ℝ≥0) (z₀ d : ℂ) (w₀ : ℂ × ℂ) :
    ‖w₀‖<(stateRadius A T z₀ d w₀ : ℝ) := by
  simp only [stateRadius,NNReal.coe_add,NNReal.coe_ofNat,coe_nnnorm]
  linarith [A.coe_nonneg,(slopeLimit A T z₀ d w₀).coe_nonneg]

theorem line_base_bound {T : ℝ≥0} {z₀ d : ℂ} {t : ℝ} (ht : t∈Icc 0 (T : ℝ)) :
    ‖z₀+(t : ℂ)*d‖≤baseLimit T z₀ d := by
  calc
    _ ≤ ‖z₀‖+‖(t : ℂ)*d‖ := norm_add_le _ _
    _ = ‖z₀‖+t*‖d‖ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    _ ≤ _ := by simp only [baseLimit,NNReal.coe_add,NNReal.coe_mul,coe_nnnorm]; gcongr; exact ht.2

/-- On any prefix with bounded actual value, the exact original ODE and energy
identity force the full state strictly inside the explicit truncation radius. -/
theorem line_state_bound {α : ℝ → ℂ × ℂ} {A T : ℝ≥0} {z₀ d : ℂ} {w₀ : ℂ × ℂ}
    {τ : ℝ} (hτ : τ∈Icc 0 (T : ℝ)) (h₀ : α 0=w₀)
    (hα : ∀ t∈Icc 0 τ, HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc 0 τ) t)
    (hvalue : ∀ t∈Icc 0 τ, ‖(α t).1‖≤A) {t : ℝ} (ht : t∈Icc 0 τ) :
    ‖α t‖<(stateRadius A T z₀ d w₀ : ℝ) := by
  have htT : t∈Icc 0 (T : ℝ) := ⟨ht.1,ht.2.trans hτ.2⟩
  have he : ‖stateEnergy (z₀+(t : ℂ)*d) (α t)‖≤energyLimit A T z₀ d w₀ := by
    have h := line_energy_bound hτ.1 hα hvalue ht
    rw [h₀] at h
    apply h.trans
    simp only [energyLimit,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm]
    gcongr
    exact htT.2
  have hv : ‖(α t).2‖^2≤(slopeLimit A T z₀ d w₀ : ℝ) := by
    simpa only [slopeLimit,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat]
      using state_slope_square_bound (hvalue t ht) (line_base_bound htT) he
  have hv' : ‖(α t).2‖≤1+(slopeLimit A T z₀ d w₀ : ℝ) := by
    have hV := (slopeLimit A T z₀ d w₀).coe_nonneg
    nlinarith [sq_nonneg (‖(α t).2‖-1)]
  rw [Prod.norm_def,max_lt_iff]
  simp only [stateRadius,NNReal.coe_add,NNReal.coe_ofNat,coe_nnnorm]
  constructor
  · have hV := (slopeLimit A T z₀ d w₀).coe_nonneg
    have hnorm := norm_nonneg w₀
    linarith [hvalue t ht]
  · have hnorm := norm_nonneg w₀
    linarith [A.coe_nonneg]

end WP.Analysis.PainleveCutoff
