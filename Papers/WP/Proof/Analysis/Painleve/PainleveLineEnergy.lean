import Papers.WP.Proof.Analysis.Painleve.PainleveCutoffExistence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Metric
open scoped NNReal

/-- The original normalized PI energy of an actual line state. -/
def stateEnergy (z : ℂ) (w : ℂ × ℂ) : ℂ := w.2^2-4*w.1^3+12*z*w.1

theorem line_energy_derivative {α : ℝ → ℂ × ℂ} {z₀ d : ℂ} {S : Set ℝ} {t : ℝ}
    (hα : HasDerivWithinAt α (lineField z₀ d t (α t)) S t) :
    HasDerivWithinAt (fun s : ℝ => stateEnergy (z₀+(s : ℂ)*d) (α s))
      (12*(α t).1*d) S t := by
  have hu : HasDerivWithinAt (fun s => (α s).1) (d*(α t).2) S t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hα
  have hv : HasDerivWithinAt (fun s => (α s).2) (d*(6*(α t).1^2-6*(z₀+(t : ℂ)*d))) S t :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hα
  have hz : HasDerivWithinAt (fun s : ℝ => z₀+(s : ℂ)*d) d S t := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const d).const_add z₀ |>.hasDerivWithinAt (s := S)
  have hd := ((hv.pow 2).sub ((hu.pow 3).const_mul 4)).add ((hz.mul hu).const_mul 12)
  convert hd using 1
  · funext s
    simp only [stateEnergy,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    ring
  · norm_num
    ring

theorem line_energy_bound {α : ℝ → ℂ × ℂ} {z₀ d : ℂ} {T A : ℝ}
    (hT : 0≤T)
    (hα : ∀ t∈Icc 0 T, HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc 0 T) t)
    (hvalue : ∀ t∈Icc 0 T, ‖(α t).1‖≤A) {t : ℝ} (ht : t∈Icc 0 T) :
    ‖stateEnergy (z₀+(t : ℂ)*d) (α t)‖ ≤ ‖stateEnergy z₀ (α 0)‖+12*A*‖d‖*t := by
  have hA : 0≤A := (norm_nonneg _).trans (hvalue 0 ⟨le_rfl,hT⟩)
  have hbound : ∀ s∈Icc 0 T, ‖12*(α s).1*d‖≤12*A*‖d‖ := by
    intro s hs
    simp only [norm_mul]
    norm_num only [Complex.norm_ofNat]
    gcongr
    exact hvalue s hs
  have he := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => line_energy_derivative (hα s hs)) hbound
    (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT⟩) ht
  simp only [Complex.ofReal_zero,zero_mul,add_zero,sub_zero,Real.norm_eq_abs,
    abs_of_nonneg ht.1] at he
  have hn := norm_le_norm_add_norm_sub (stateEnergy z₀ (α 0))
    (stateEnergy (z₀+(t : ℂ)*d) (α t))
  rw [norm_sub_rev] at hn
  linarith

theorem state_slope_square_bound {z : ℂ} {w : ℂ × ℂ} {A B H : ℝ}
    (ha : ‖w.1‖≤A) (hb : ‖z‖≤B) (he : ‖stateEnergy z w‖≤H) :
    ‖w.2‖^2≤H+4*A^3+12*B*A := by
  have hA : 0≤A := (norm_nonneg _).trans ha
  have hB : 0≤B := (norm_nonneg _).trans hb
  have hid : w.2^2=stateEnergy z w+4*w.1^3-12*z*w.1 := by unfold stateEnergy; ring
  calc
    _ = ‖w.2^2‖ := (norm_pow _ _).symm
    _ = ‖stateEnergy z w+4*w.1^3-12*z*w.1‖ := by rw [hid]
    _ ≤ ‖stateEnergy z w‖+‖4*w.1^3‖+‖12*z*w.1‖ := by
      have h₁ := norm_add_le (stateEnergy z w) (4*w.1^3)
      have h₂ := norm_sub_le (stateEnergy z w+4*w.1^3) (12*z*w.1)
      linarith
    _ = ‖stateEnergy z w‖+4*‖w.1‖^3+12*‖z‖*‖w.1‖ := by
      simp only [norm_mul,norm_pow]
      norm_num
    _ ≤ _ := by gcongr

end WP.Analysis.PainleveCutoff
