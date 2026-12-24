import Papers.WP.Proof.Analysis.Painleve.GIKMWideAnalytic

noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open Set Complex
open WP.External.PainleveAnalytic

noncomputable def rotationFactor (k : ℤ) : ℂ :=
  Complex.exp (-Complex.I*((4*Real.pi*k/5:ℝ):ℂ))

lemma rotationFactor_ne_zero (k : ℤ) : rotationFactor k≠0 := Complex.exp_ne_zero _

lemma rotationFactor_fifth (k : ℤ) : rotationFactor k^5=1 := by
  unfold rotationFactor
  rw [←Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I (-2*k) using 1
  congr 1
  push_cast
  ring

lemma rotationFactor_periodic (k : ℤ) : rotationFactor (k+5)=rotationFactor k := by
  unfold rotationFactor
  have he : -Complex.I*((4*Real.pi*(k+5)/5:ℝ):ℂ)=
    -Complex.I*((4*Real.pi*k/5:ℝ):ℂ)+((-2:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    push_cast
    ring
  simp only [Int.cast_add,Int.cast_ofNat]
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma rotationFactor_square (k : ℤ) :
    rotationFactor k^2=Complex.exp (-Complex.I*((8*Real.pi*k/5:ℝ):ℂ)) := by
  unfold rotationFactor
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma rotationFactor_mul_ray (k : ℤ) (t φ : ℝ) :
    rotationFactor k*ray φ t=ray (φ-4*Real.pi*k/5) t := by
  unfold rotationFactor ray
  rw [mul_comm (t:ℂ),←mul_assoc,←Complex.exp_add]
  have he : -Complex.I*((4*Real.pi*k/5:ℝ):ℂ)+Complex.I*(φ:ℂ)=
      Complex.I*((φ-4*Real.pi*k/5:ℝ):ℂ) := by push_cast; ring
  rw [he]
  ring

end WP.Analysis.PainleveGIKMActual
