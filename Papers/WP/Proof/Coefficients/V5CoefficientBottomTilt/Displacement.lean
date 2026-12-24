import Papers.WP.Proof.Coefficients.UniformSaddleCompactLower
import Papers.WP.Proof.Coefficients.UnscaledLegendreDefect

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.BottomTilt
open Set Filter WP.Coefficients
open scoped Topology

lemma bottom_complexity_cast (g : ℕ) (hg : 1≤g) :
    (complexity g 1:ℝ)=2*(g:ℝ)-1 := by
  unfold complexity
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

lemma bottom_codimension_cast (g k : ℕ) (hg : 1≤g) (hk : k≤3*g-2) :
    ((3*g-2-k:ℕ):ℝ)+(k:ℝ)+2=3*(g:ℝ) := by
  exact_mod_cast (show 3*g-2-k+k+2=3*g by omega)

lemma bottom_mean_and_displacement (g k : ℕ) (hg : 2≤g)
    (hkg : (k:ℝ)≤(g:ℝ)/4) (hk : k≤3*g-2) :
    ((3*g-2-k:ℕ):ℝ)/(complexity g 1:ℝ)∈Icc (1:ℝ) (3/2) ∧
    (complexity g 1:ℝ)*(3/2-((3*g-2-k:ℕ):ℝ)/(complexity g 1:ℝ))=(k:ℝ)+1/2 := by
  have hhc := bottom_complexity_cast g (by omega)
  have hmc := bottom_codimension_cast g k (by omega) hk
  have hgR : (2:ℝ)≤g := by exact_mod_cast hg
  have hh : 0<(complexity g 1:ℝ) := by linarith
  constructor
  · constructor
    · apply (le_div_iff₀ hh).mpr
      nlinarith
    · apply (div_le_iff₀ hh).mpr
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  · field_simp
    nlinarith

lemma bottom_rate_function_bound (g k : ℕ) (hg : 1≤g) (hk : k≤3*g-2) (B : ℝ) (hB : 0≤B) :
    (complexity g 1:ℝ)*B*(3/2-((3*g-2-k:ℕ):ℝ)/(complexity g 1:ℝ))^2≤
      B*((k:ℝ)+1)^2/g := by
  have hc := bottom_complexity_cast g hg
  have hm := bottom_codimension_cast g k hg hk
  have hgR : (1:ℝ)≤g := by exact_mod_cast hg
  have hgp : (0:ℝ)<g := by linarith
  have hhp : 0<(complexity g 1:ℝ) := by linarith
  have he : (complexity g 1:ℝ)*(3/2-((3*g-2-k:ℕ):ℝ)/(complexity g 1:ℝ))=(k:ℝ)+1/2 := by
    field_simp
    nlinarith
  have hlin : (complexity g 1:ℝ)*3-2*((3*g-2-k:ℕ):ℝ)=2*(k:ℝ)+1 := by linarith
  have hEq : (complexity g 1:ℝ)*B*(3/2-((3*g-2-k:ℕ):ℝ)/(complexity g 1:ℝ))^2=
      B*((k:ℝ)+1/2)^2/(complexity g 1:ℝ) := by
    field_simp
    rw [hlin]
  rw [hEq]
  calc
    _≤B*((k:ℝ)+1)^2/(complexity g 1:ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]) hB) hhp.le
    _≤_ := div_le_div_of_nonneg_left (by positivity) hgp (by linarith)

end WP.V5.CoefficientsVolume.BottomTilt
