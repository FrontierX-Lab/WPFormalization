import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.ActualSourceHarmonicGaussian
/-! The actual bounded-displacement theorem gives the reciprocal of the central
Gaussian mass with inverse-h error, after an explicit sufficiently large h. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsMarkedHarmonicProof
open WP.Analysis WP.V5.FoundationsHarmonicGaussianProof Set

lemma harmonic_central_reciprocal_bounded (B:ℝ) (hB:0≤B) :
    ∃C:ℝ,0<C ∧ ∃H:ℕ,4≤H ∧ ∀h≥H,∀Y∈Icc (0:ℝ) y₀,∀m:ℕ,
      |(m:ℝ)-3*(h:ℝ)/2|≤B →
      |(Real.sqrt (2*Real.pi*(h:ℝ)*harmonicVariance Y))⁻¹/harmonicSumMass Y h m-1|≤C/(h:ℝ) := by
  obtain ⟨C,hC,H0,hH0,herror⟩ := harmonic_bounded_displacement_gaussian_proved B hB
  obtain ⟨c,V,s,hc,hV,hs,hvar⟩ := harmonic_uniform_bounds
  let D := B^2/(2*c)
  let L := C+D
  have hD : 0≤D := by dsimp [D];positivity
  have hL : 0<L := by dsimp [L];linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*L)
  refine ⟨2*L,by positivity,max H0 (max 4 N),by omega,?_⟩
  intro h hh Y hY m hm
  have hh4 : 4≤h := by omega
  have hhR : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hNh : (N:ℝ)≤h := by exact_mod_cast (show N≤h by omega)
  have hLhalf : L/(h:ℝ)≤1/2 := (div_le_iff₀ hhR).mpr (by linarith)
  let v := harmonicVariance Y
  let d := (m:ℝ)-3*(h:ℝ)/2
  let x := d^2/(2*(h:ℝ)*v)
  let e := Real.exp (-x)
  let g0 := (Real.sqrt (2*Real.pi*(h:ℝ)*v))⁻¹
  let mass := harmonicSumMass Y h m
  have hv : 0<v := harmonicVariance_pos Y hY
  have hg0 : 0<g0 := by dsimp [g0];positivity
  have he : 0<e := Real.exp_pos _
  have hx : 0≤x := by dsimp [x];positivity
  have he1 : e≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hxD : x≤D/(h:ℝ) := by
    have hvC : c≤v := (hvar Y hY).2.2.1
    have hd2 : d^2≤B^2 := by have he:=sq_le_sq₀ (abs_nonneg d) hB |>.mpr hm;simpa only [sq_abs] using he
    calc
      _≤B^2/(2*(h:ℝ)*v) := div_le_div_of_nonneg_right hd2 (by positivity)
      _≤B^2/(2*(h:ℝ)*c) := div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (by nlinarith)
      _=D/(h:ℝ) := by dsimp [D];ring
  have hq := herror h (by omega) Y hY m hm
  change |mass/(Real.exp (-d^2/(2*(h:ℝ)*v))/Real.sqrt (2*Real.pi*(h:ℝ)*v))-1|≤C/(h:ℝ) at hq
  rw [show -d^2/(2*(h:ℝ)*v)= -x by dsimp [x];ring] at hq
  change |mass/(e/Real.sqrt (2*Real.pi*(h:ℝ)*v))-1|≤C/(h:ℝ) at hq
  have hgauss : e/Real.sqrt (2*Real.pi*(h:ℝ)*v)=g0*e := by dsimp [g0];ring
  rw [hgauss] at hq
  have hcentral : |mass/g0-1|≤L/(h:ℝ) := by
    have hid : mass/g0-1=(mass/(g0*e)-1)*e+(e-1) := by field_simp;ring
    rw [hid]
    calc
      _≤|(mass/(g0*e)-1)*e|+|e-1| := abs_add_le _ _
      _=|mass/(g0*e)-1| *e+|e-1| := by rw [abs_mul,abs_of_pos he]
      _≤(C/(h:ℝ))*e+x := add_le_add (mul_le_mul_of_nonneg_right hq he.le) (abs_exp_neg_sub_one_le x hx)
      _≤C/(h:ℝ)+D/(h:ℝ) := add_le_add (mul_le_of_le_one_right (by positivity) he1) hxD
      _=L/(h:ℝ) := by dsimp [L];ring
  have hcentralPos : 0 < mass/g0 := by
    have ha := (abs_le.mp (hcentral.trans hLhalf)).1
    linarith
  have hcentralHalf : 1/2 ≤ mass/g0 := by
    have ha := (abs_le.mp (hcentral.trans hLhalf)).1
    linarith
  have hid : g0/mass-1= -(mass/g0-1)/(mass/g0) := by
    have hm0 : mass≠0 := by intro hz;simp [hz] at hcentralPos
    field_simp
    ring
  rw [hid,abs_div,abs_neg,abs_of_pos hcentralPos]
  calc
    _≤(L/(h:ℝ))/(mass/g0) := div_le_div_of_nonneg_right hcentral hcentralPos.le
    _≤(L/(h:ℝ))/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hcentralHalf
    _=(2*L)/(h:ℝ) := by ring

end WP.V5.FoundationsMarkedHarmonicProof
