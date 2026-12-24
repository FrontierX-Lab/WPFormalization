import Papers.WP.Proof.Coefficients.V5TriangularUniform.FourierInversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

lemma characteristic_power_decay (p : PMF ℕ) (h : ℕ) (θ : ℝ) :
    ‖lawCharacteristic p θ‖^h≤
      Real.exp (-(h:ℝ)*atomMass p 0*atomMass p 1*(1-Real.cos θ)) := by
  have hd : 0≤atomMass p 0*atomMass p 1*(1-Real.cos θ) :=
    mul_nonneg (mul_nonneg (atom_nonneg p 0) (atom_nonneg p 1)) (sub_nonneg.mpr (Real.cos_le_one θ))
  have hdef : ‖lawCharacteristic p θ‖^2≤1-2*(atomMass p 0*atomMass p 1*(1-Real.cos θ)) := by
    convert two_atom_fourier_contraction_proof p θ using 1
    ring
  have hh := PositiveConvolution.norm_le_exp_of_sq_deficit (‖lawCharacteristic p θ‖)
    (atomMass p 0*atomMass p 1*(1-Real.cos θ)) (norm_nonneg _) hd hdef
  have hp := pow_le_pow_left₀ (norm_nonneg _) hh h
  rw [←Real.exp_nat_mul] at hp
  convert hp using 1
  congr 1
  ring

lemma characteristic_gaussian_angle_bound (p : PMF ℕ) (h : ℕ) (z c : ℝ)
    (hz : 0<z) (hc : 0<c) (hlow : c*z≤atomMass p 0*atomMass p 1)
    (θ : ℝ) (hθ : |θ|≤Real.pi) :
    ‖lawCharacteristic p θ‖^h≤Real.exp (-(2*c/Real.pi^2)*(h:ℝ)*z*θ^2) := by
  have hcos : 2/Real.pi^2*θ^2≤1-Real.cos θ := by linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
  have hθnon : 0≤1-Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have h1 := mul_le_mul_of_nonneg_right hlow hθnon
  have h2 := mul_le_mul_of_nonneg_left hcos (mul_nonneg hc.le hz.le)
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (Nat.cast_nonneg (α:=ℝ) h)
  apply (characteristic_power_decay p h θ).trans
  apply Real.exp_le_exp.mpr
  convert neg_le_neg h3 using 1 <;>ring

lemma scaled_characteristic_gaussian_bound (p : PMF ℕ) (h : ℕ) (z c C : ℝ)
    (hh : 1≤h) (hz : 0<z) (hc : 0<c) (hC : 0<C)
    (hlow : c*z≤atomMass p 0*atomMass p 1) (hvar : lawVariance p≤C*z)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2))
    (t : ℝ) (ht : |t/Real.sqrt ((h:ℝ)*lawVariance p)|≤Real.pi) :
    ‖lawCharacteristic p (t/Real.sqrt ((h:ℝ)*lawVariance p))‖^h≤
      Real.exp (-(2*c/(Real.pi^2*C))*t^2) := by
  have hp : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have hv : 0<lawVariance p := lt_of_lt_of_le (mul_pos hc hz) (hlow.trans (variance_two_atom_lower_proof p hsecond))
  have hs : 0<Real.sqrt ((h:ℝ)*lawVariance p) := Real.sqrt_pos.mpr (mul_pos hp hv)
  have he : (2*c/Real.pi^2)*(h:ℝ)*z*(t/Real.sqrt ((h:ℝ)*lawVariance p))^2=
      (2*c/Real.pi^2)*(z/lawVariance p)*t^2 := by
    rw [div_pow,Real.sq_sqrt (mul_nonneg hp.le hv.le)]
    field_simp
  have hr : (1:ℝ)/C≤z/lawVariance p := (div_le_div_iff₀ hC hv).mpr (by nlinarith only [hvar])
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by positivity : 0≤2*c/Real.pi^2)) (sq_nonneg t)
  have hb := characteristic_gaussian_angle_bound p h z c hz hc hlow _ ht
  have hb' : ‖lawCharacteristic p (t/Real.sqrt ((h:ℝ)*lawVariance p))‖^h ≤
      Real.exp (-((2*c/Real.pi^2)*(z/lawVariance p)*t^2)) := by
    convert hb using 1
    congr 1
    rw [←he]
    ring
  apply hb'.trans
  apply Real.exp_le_exp.mpr
  have heC : (2*c/Real.pi^2)*(1/C)=2*c/(Real.pi^2*C) := by field_simp
  rw [heC] at hm
  convert neg_le_neg hm using 1
  ring


end WP.V5.CoefficientsVolume.TriangularUniform
