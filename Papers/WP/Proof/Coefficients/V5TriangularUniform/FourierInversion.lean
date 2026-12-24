import Papers.WP.Proof.Coefficients.V5TriangularUniform.IidCharacteristic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

lemma integer_phase_integral (n : ℤ) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi,Complex.exp (((n:ℝ)*θ:ℝ)*Complex.I))=
      if n=0 then (2*Real.pi:ℝ) else 0 := by
  by_cases hn : n=0
  · subst n
    simp
    ring
  · have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
    rw [ite_eq_right hn]
    have hh := intervalIntegral.integral_comp_mul_left (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I))
      (a:= -Real.pi) (b:=Real.pi) hnR
    have hneg : (n:ℝ)*(-Real.pi)= -((n:ℝ)*Real.pi) := by ring
    rw [hneg,integral_exp_mul_I_eq_sin,Real.sin_int_mul_pi] at hh
    simpa only [Complex.ofReal_zero,mul_zero,smul_zero] using hh

lemma orthogonal_phase_integral (j m : ℕ) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi,
      Complex.exp (-(Complex.I*θ*m))*Complex.exp (Complex.I*θ*j))=
      if j=m then (2*Real.pi:ℝ) else 0 := by
  have he (θ : ℝ) : Complex.exp (-(Complex.I*θ*m))*Complex.exp (Complex.I*θ*j)=
      Complex.exp (((((j:ℤ)-m:ℤ):ℝ)*θ:ℝ)*Complex.I) := by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integer_phase_integral]
  by_cases hj : j=m
  · subst j
    simp
  · have hn : (j:ℤ)-(m:ℤ)≠0 := by omega
    simp only [ite_eq_right hn,ite_eq_right hj]

lemma probability_fourier_inversion (p : PMF ℕ) (m : ℕ) :
    (atomMass p m:ℂ)=((2*Real.pi:ℝ):ℂ)⁻¹*
      ∫ θ : ℝ in (-Real.pi)..Real.pi,Complex.exp (-(Complex.I*θ*m))*lawCharacteristic p θ := by
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μ := ⟨by simpa only [μ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
    (measure_Ioc_lt_top : volume (Ioc (-Real.pi) Real.pi)<⊤)⟩
  let F : ℕ→ℝ→ℂ := fun j θ => Complex.exp (-(Complex.I*θ*m))*(atomMass p j:ℂ)*Complex.exp (Complex.I*θ*j)
  have hnorm (j : ℕ) (θ : ℝ) : ‖F j θ‖=atomMass p j := by
    have hn : ‖Complex.exp (-(Complex.I*θ*m))‖=1 := by
      rw [Complex.exp_neg,norm_inv,phase_norm,inv_one]
    dsimp only [F]
    rw [norm_mul,norm_mul,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (atom_nonneg p j),one_mul,phase_norm,mul_one]
  have hhs : HasSum (fun j : ℕ => ∫ θ : ℝ,F j θ ∂μ)
      (∫ θ : ℝ,Complex.exp (-(Complex.I*θ*m))*lawCharacteristic p θ ∂μ) := by
    apply hasSum_integral_of_dominated_convergence (fun j (_θ : ℝ) => atomMass p j)
      (fun j => (show Continuous (F j) by dsimp only [F];fun_prop).aestronglyMeasurable)
      (fun j => ae_of_all _ (fun θ => (hnorm j θ).le))
      (ae_of_all _ (fun _ => (atom_hasSum_one p).summable))
      (by simpa only [(atom_hasSum_one p).tsum_eq] using (integrable_const (1:ℝ) : Integrable (fun _ : ℝ => (1:ℝ)) μ))
    apply ae_of_all
    intro θ
    convert (characteristic_hasSum p θ).mul_left (Complex.exp (-(Complex.I*θ*m))) using 1
    funext j
    dsimp only [F]
    ring
  have hπ : -Real.pi≤Real.pi := by linarith [Real.pi_pos]
  have hterm (j : ℕ) : (∫ θ : ℝ,F j θ ∂μ)=
      if j=m then (atomMass p m:ℂ)*(2*Real.pi:ℝ) else 0 := by
    rw [show (∫ θ : ℝ,F j θ ∂μ)=∫ θ : ℝ in (-Real.pi)..Real.pi,F j θ from (intervalIntegral.integral_of_le hπ).symm]
    have he : F j=(fun θ : ℝ => (atomMass p j:ℂ)*(Complex.exp (-(Complex.I*θ*m))*Complex.exp (Complex.I*θ*j))) := by
      funext θ
      dsimp only [F]
      ring
    rw [he,intervalIntegral.integral_const_mul,orthogonal_phase_integral]
    split_ifs with hj
    · subst j
      rfl
    · simp
  simp_rw [hterm] at hhs
  have he := hhs.unique (hasSum_ite_eq m ((atomMass p m:ℂ)*(2*Real.pi:ℝ)))
  change (∫ θ : ℝ in Ioc (-Real.pi) Real.pi,Complex.exp (-(Complex.I*θ*m))*lawCharacteristic p θ)=_ at he
  rw [intervalIntegral.integral_of_le hπ,he]
  have hn : ((2*Real.pi:ℝ):ℂ)≠0 := by exact_mod_cast (show (2*Real.pi:ℝ)≠0 by positivity)
  field_simp

lemma iid_fourier_inversion (p : PMF ℕ) (h m : ℕ) :
    (iidSumMass p h m:ℂ)=((2*Real.pi:ℝ):ℂ)⁻¹*
      ∫ θ : ℝ in (-Real.pi)..Real.pi,Complex.exp (-(Complex.I*θ*m))*(lawCharacteristic p θ)^h := by
  simpa only [characteristic_iid,iidSumMass] using probability_fourier_inversion (iidSumLaw p h) m

end WP.V5.CoefficientsVolume.TriangularUniform
