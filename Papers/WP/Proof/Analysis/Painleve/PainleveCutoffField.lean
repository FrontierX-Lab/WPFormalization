import Papers.WP.Proof.Analysis.Painleve.ComplexCoordinateClamp
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Metric
open scoped NNReal

/-- The actual PI state field along the complex line z=z₀+td. -/
def lineField (z₀ d : ℂ) (t : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (d*w.2,d*(6*w.1^2-6*(z₀+(t : ℂ)*d)))

/-- A globally bounded Lipschitz field obtained by actual coordinate truncation. -/
def cutoffField (R : ℝ≥0) (z₀ d : ℂ) (t : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  lineField z₀ d t (stateClamp R w)

def fieldLipschitzConstant (R : ℝ≥0) (d : ℂ) : ℝ≥0 := ‖d‖₊*(2+48*R)

def fieldBound (R T : ℝ≥0) (z₀ d : ℂ) : ℝ≥0 :=
  ‖d‖₊*(2*R+24*R^2+6*‖z₀‖₊+6*T*‖d‖₊)

theorem cutoffField_eq {R : ℝ≥0} {z₀ d : ℂ} {t : ℝ} {w : ℂ × ℂ}
    (hw : ‖w‖≤R) : cutoffField R z₀ d t w=lineField z₀ d t w := by
  rw [cutoffField,stateClamp_eq hw]

private theorem clamped_square_sub_bound (R : ℝ≥0) (u v : ℂ × ℂ) :
    ‖(stateClamp R u).1^2-(stateClamp R v).1^2‖ ≤ 8*R*‖u-v‖ := by
  have hu := complexClamp_norm_le R.coe_nonneg u.1
  have hv := complexClamp_norm_le R.coe_nonneg v.1
  have hD := (stateClamp_lipschitz R).norm_sub_le u v
  simp only [NNReal.coe_ofNat] at hD
  have hcoord : ‖(stateClamp R u).1-(stateClamp R v).1‖≤2*‖u-v‖ :=
    (norm_fst_le (stateClamp R u-stateClamp R v)).trans hD
  have hsum : ‖(stateClamp R u).1+(stateClamp R v).1‖≤4*R := by
    have h := norm_add_le (stateClamp R u).1 (stateClamp R v).1
    change ‖complexClamp R u.1+complexClamp R v.1‖ ≤ 4*R
    exact h.trans (by change ‖complexClamp R u.1‖+‖complexClamp R v.1‖≤4*R; linarith)
  rw [show (stateClamp R u).1^2-(stateClamp R v).1^2 =
      ((stateClamp R u).1+(stateClamp R v).1)*((stateClamp R u).1-(stateClamp R v).1) by ring,
    norm_mul]
  calc
    _ ≤ (4*(R : ℝ))*(2*‖u-v‖) := mul_le_mul hsum hcoord (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem cutoffField_lipschitz (R : ℝ≥0) (z₀ d : ℂ) (t : ℝ) :
    LipschitzWith (fieldLipschitzConstant R d) (cutoffField R z₀ d t) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hD := (stateClamp_lipschitz R).norm_sub_le u v
  simp only [NNReal.coe_ofNat] at hD
  have hcoord : ‖(stateClamp R u).2-(stateClamp R v).2‖≤2*‖u-v‖ :=
    (norm_snd_le (stateClamp R u-stateClamp R v)).trans hD
  have hsquare := clamped_square_sub_bound R u v
  simp only [dist_eq_norm,cutoffField,lineField,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    max_le_iff,fieldLipschitzConstant,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,coe_nnnorm]
  rw [show max ‖u.1-v.1‖ ‖u.2-v.2‖ = ‖u-v‖ from rfl]
  constructor
  · rw [← mul_sub,norm_mul]
    have h := mul_le_mul_of_nonneg_left hcoord (norm_nonneg d)
    calc
      _ ≤ ‖d‖*(2*‖u-v‖) := h
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg d) (mul_nonneg R.coe_nonneg (norm_nonneg (u-v)))]
  · rw [← mul_sub,show (6*(stateClamp R u).1^2-6*(z₀+(t : ℂ)*d))-
        (6*(stateClamp R v).1^2-6*(z₀+(t : ℂ)*d)) =
        6*((stateClamp R u).1^2-(stateClamp R v).1^2) by ring,norm_mul,norm_mul]
    norm_num only [Complex.norm_ofNat]
    calc
      _ ≤ ‖d‖*(6*(8*(R : ℝ)*‖u-v‖)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg d) (norm_nonneg (u-v))]

theorem cutoffField_continuous_time (R : ℝ≥0) (z₀ d : ℂ) (w : ℂ × ℂ) :
    Continuous (fun t : ℝ => cutoffField R z₀ d t w) := by
  unfold cutoffField lineField
  fun_prop

theorem cutoffField_norm_le (R T : ℝ≥0) (z₀ d : ℂ) {t : ℝ}
    (ht : t∈Icc 0 (T : ℝ)) (w : ℂ × ℂ) : ‖cutoffField R z₀ d t w‖≤fieldBound R T z₀ d := by
  have hu := complexClamp_norm_le R.coe_nonneg w.1
  have hv := complexClamp_norm_le R.coe_nonneg w.2
  change ‖(stateClamp R w).1‖ ≤ 2*R at hu
  change ‖(stateClamp R w).2‖ ≤ 2*R at hv
  have hz : ‖z₀+(t : ℂ)*d‖≤‖z₀‖+T*‖d‖ := by
    calc
      _ ≤ ‖z₀‖+‖(t : ℂ)*d‖ := norm_add_le _ _
      _ = ‖z₀‖+t*‖d‖ := by simp [abs_of_nonneg ht.1]
      _ ≤ _ := by gcongr; exact ht.2
  simp only [cutoffField,lineField,Prod.norm_def,max_le_iff,fieldBound,NNReal.coe_mul,
    NNReal.coe_add,NNReal.coe_pow,NNReal.coe_ofNat,coe_nnnorm,norm_mul]
  constructor
  · calc
      _ ≤ ‖d‖*(2*(R : ℝ)) := by gcongr
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg (R : ℝ),norm_nonneg z₀,mul_nonneg T.coe_nonneg (norm_nonneg d)]
  · have hn := norm_sub_le (6*(stateClamp R w).1^2) (6*(z₀+(t : ℂ)*d))
    simp only [norm_mul,norm_pow] at hn
    norm_num only [Complex.norm_ofNat] at hn
    calc
      _ ≤ ‖d‖*(6*‖(stateClamp R w).1‖^2+6*‖z₀+(t : ℂ)*d‖) := by gcongr
      _ ≤ ‖d‖*(6*(2*(R : ℝ))^2+6*(‖z₀‖+T*‖d‖)) := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg d)
        nlinarith [R.coe_nonneg]

end WP.Analysis.PainleveCutoff
