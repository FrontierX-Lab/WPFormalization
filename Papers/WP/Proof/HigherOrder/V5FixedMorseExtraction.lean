import Papers.WP.Proof.HigherOrder.V5NormalizedMorseDomain
import Papers.WP.Proof.Analysis.UniformMorseFiniteModel

/-! The original finite Morse source integral on a fixed spatial cutoff has
single-factorial Gaussian extraction on a linear order window. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace WP.Analysis.V5
lemma finiteMorseAmplitude_gevrey_one_norm_bound (a:ℕ→ℂ→ℂ) (C B h:ℝ) (J:ℕ) (z:ℂ)
    (hC:0≤C) (hB:0≤B) (hh:0<h)
    (ha:∀s≤J,‖a s z‖≤C*B^s*(s.factorial:ℝ))
    (hwindow:B*((J:ℝ)+1)/h≤1/2) :
    ‖finiteMorseAmplitude a h J z‖≤2*C := by
  calc _ ≤ ∑s∈Finset.range (J+1),‖a s z/(h:ℂ)^s‖:=norm_sum_le _ _
       _ ≤ ∑s∈Finset.range (J+1),C*(B^s*(s.factorial:ℝ)/h^s) := by
         apply Finset.sum_le_sum
         intro s hs
         rw[norm_div,norm_pow,Complex.norm_of_nonneg hh.le]
         exact (div_le_div_of_nonneg_right (ha s (Nat.le_of_lt_succ (Finset.mem_range.mp hs))) (pow_nonneg hh.le _)).trans_eq (by ring)
       _ = C*∑s∈Finset.range (J+1),B^s*(s.factorial:ℝ)/h^s := (Finset.mul_sum _ _ _).symm
       _ ≤ C*2:=mul_le_mul_of_nonneg_left (gaussian_gevrey_one_prefix_bound B h hB hh J hwindow) hC
       _ = _:=by ring


lemma uniform_finite_morse_gevrey_one_connector_bound (φ U:ℂ→ℂ) (a b:ℕ→ℂ→ℂ)
    (C B Cw h r R S:ℝ) (J:ℕ) (ep en:ℂ)
    (hC:0≤C) (hB:0≤B) (_hCw:0≤Cw) (hh:0<h) (hr:0<r) (hrR:r<R) (hrS:r<S)
    (hφ:DifferentiableOn ℂ φ (Metric.ball 0 S))
    (ha:∀s≤J,DifferentiableOn ℂ (a s) (Metric.ball 0 S))
    (hb:∀s≤J,DifferentiableOn ℂ (b s) (Metric.ball 0 R))
    (hU:DifferentiableOn ℂ U (Metric.ball 0 R))
    (hmap:MapsTo U (Metric.ball 0 R) (Metric.ball 0 S))
    (hjet:∀z∈Metric.ball (0:ℂ) R,φ (U z)=-z^2/2 ∧ ∀s≤J,a s (U z)*deriv U z=b s z)
    (hbound:∀s≤J,∀z∈Metric.ball (0:ℂ) R,‖b s z‖≤C*B^s*(s.factorial:ℝ))
    (hwindow:B*((J:ℝ)+1)/h≤1/2)
    (hep:‖ep‖≤r/4) (hen:‖en‖≤r/4) (hclose:‖ep‖+‖en‖≤2*Cw*r^2)
    (hp:‖(r:ℂ)+ep‖<R) (hn:‖-(r:ℂ)+en‖<R)
    (hUp:U ((r:ℂ)+ep)=(r:ℂ)) (hUn:U (-(r:ℂ)+en)= -(r:ℂ)) :
    ‖finiteMorseSourceIntegral φ a h r J-
      ∑s∈Finset.range (J+1),gaussianAmplitudeIntegral b h r s‖≤
        4*C*Cw*Real.sqrt h*r^2*Real.exp (-(h/4)*r^2) := by
  have haSum:DifferentiableOn ℂ (finiteMorseAmplitude a h J) (Metric.ball 0 S) := by
    intro z hz
    apply DifferentiableWithinAt.fun_sum
    intro s hs
    exact (ha s (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) z hz).div_const _
  have hc:=fixed_morse_integral_connector_bound φ (finiteMorseAmplitude a h J) U
    (finiteMorseAmplitude b h J) h (2*C) r R S ep en hh (by positivity) hr hrR hrS hφ haSum hU hmap
    (fun z hz=>⟨(hjet z hz).1,finiteMorseAmplitude_transform a b U h J z (hjet z hz).2⟩)
    (fun z hz=>finiteMorseAmplitude_gevrey_one_norm_bound b C B h J z hC hB hh
      (fun s hs=>hbound s hs z hz) hwindow) hep hen hp hn hUp hUn
  rw[←finiteMorseSource_gaussian_eq b h r R J hr.le hrR hb]
  change ‖(Real.sqrt h:ℂ)*_-(Real.sqrt h:ℂ)*_‖≤_
  rw[←mul_sub,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg h)]
  have he:(fun u:ℝ=>Complex.exp ((h:ℂ)*(-(u:ℂ)^2/2))*finiteMorseAmplitude b h J (u:ℂ))=
      (fun u:ℝ=>Complex.exp (-(h:ℂ)/2*(u:ℂ)^2)*finiteMorseAmplitude b h J (u:ℂ)) := by
    funext u
    congr 2
    ring
  rw[he]
  apply (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg h)).trans
  calc _ ≤ Real.sqrt h*(2*C*Real.exp (-(h/4)*r^2)*(2*Cw*r^2)) := by
             gcongr
       _ = _:=by ring


lemma linear_sqrt_exponential_bound (b h : ℝ) (hb : 0 < b) (hh1 : 1 ≤ h) :
    Real.sqrt h * Real.exp (-b * h) ≤ (2 / b) * Real.exp (-(b / 2) * h) := by
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hs : Real.sqrt h ≤ h := (Real.sqrt_le_iff).mpr ⟨hh.le, by nlinarith⟩
  have he := exp_neg_linear_gevrey_one_bound (b / 2) h (half_pos hb) hh 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at he
  have hm : h * Real.exp (-(b / 2) * h) ≤ 2 / b := by
    apply (mul_le_mul_of_nonneg_left he hh.le).trans_eq
    field_simp
  have hx : Real.exp (-b * h) = Real.exp (-(b / 2) * h) * Real.exp (-(b / 2) * h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hx]
  calc
    _ = (Real.sqrt h * Real.exp (-(b / 2) * h)) * Real.exp (-(b / 2) * h) := by ring
    _ ≤ (h * Real.exp (-(b / 2) * h)) * Real.exp (-(b / 2) * h) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le

/-- Common parameter constants for the original source integral and original
Gaussian coefficients, with a fixed cutoff and a genuinely linear order range.
The stronger amplitude bound is supplied by the constructed G1 Morse-domain
lemma, while every contour, inverse and endpoint identity is the original one. -/
lemma fixed_morse_source_gevrey_one
    {F a y : ℂ × ℂ → ℂ} {f : ℕ → ℂ → ℂ} {B : ℝ}
    (d : NormalizedMorseModelDomain F a y f B) (hB : 0 < B)
    (hstrong : ∀ δ : ℂ, ‖δ‖ < d.rho → ∀ j u, u ∈ Metric.closedBall (0 : ℂ) d.R →
      ‖morseTransformedAmplitude a y f d.U j (δ,u)‖ ≤ d.D * B ^ j * (j.factorial : ℝ)) :
    ∀ τ ∈ Ioc (0 : ℝ) d.rho, ∃ A E c H : ℝ,
      0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < H ∧ ∀ δ : ℂ, ‖δ‖ < d.rho →
      ∀ h : ℝ, H ≤ h → ∀ J K : ℕ, K ≤ J → B * ((J : ℝ) + 1) / h ≤ 1 / 2 →
        (K : ℝ) ≤ c * h →
      ‖finiteMorseSourceIntegral (fun u : ℂ => F (δ,u))
          (fun j u => morseSourceAmplitude a y f j (δ,u)) h τ J -
        (Real.sqrt (2 * Real.pi) : ℂ) * ∑ j ∈ Finset.range (K + 1),
          gaussianModelCoefficient (fun s u => morseTransformedAmplitude a y f d.U s (δ,u)) j /
            (h : ℂ) ^ j‖ ≤ A * E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by
  intro τ hτ
  have ht : 0 < τ := hτ.1
  have hDpos : 0 < d.D := d.D_pos
  have hwpos : 0 < d.Cw := d.Cw_pos
  have hτR : τ ≤ d.R / 2 := hτ.2.trans d.rho_R
  have hτR' : τ < d.R := hτR.trans_lt (half_lt_self d.R_pos)
  have hτS : τ < d.S := hτ.2.trans_lt d.rho_S
  obtain ⟨Ag, Eg, c, Hg, hAg, hEg, hc, hHg, hgauss⟩ :=
    gaussian_model_uniform_gevrey_one_linear_window d.D B d.R τ
      d.D_pos.le hB.le d.R_pos hτ.1 hτR
  let b : ℝ := τ ^ 2 / 4
  let Q : ℝ := 4 * d.D * d.Cw * τ ^ 2 * (2 / b)
  let E : ℝ := Eg + (b / 2)⁻¹
  let A : ℝ := Ag + Q + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hEgE : Eg ≤ E := by dsimp [E]; exact le_add_of_nonneg_right (inv_nonneg.mpr (half_pos hb).le)
  have hiE : (b / 2)⁻¹ ≤ E := by dsimp [E]; linarith
  refine ⟨A, E, c, max Hg 1, hA, hE, hc, hHg.trans_le (le_max_left _ _), ?_⟩
  intro δ hδ h hhH J K hKJ hwin hK
  have hhg : Hg ≤ h := (le_max_left _ _).trans hhH
  have hh1 : 1 ≤ h := (le_max_right _ _).trans hhH
  have hh : 0 < h := zero_lt_one.trans_le hh1
  obtain ⟨hpq, hnq, hpq4, hnq4, hp, hn, hUp, hUn⟩ := d.endpoints δ hδ τ hτ
  let ep : ℂ := d.W (δ,(τ : ℂ)) - (τ : ℂ)
  let en : ℂ := d.W (δ,-(τ : ℂ)) + (τ : ℂ)
  have heP : (τ : ℂ) + ep = d.W (δ,(τ : ℂ)) := by dsimp [ep]; ring
  have heN : -(τ : ℂ) + en = d.W (δ,-(τ : ℂ)) := by dsimp [en]; ring
  have hconnector := uniform_finite_morse_gevrey_one_connector_bound
    (fun u : ℂ => F (δ,u)) (fun u : ℂ => d.U (δ,u))
    (fun s u => morseSourceAmplitude a y f s (δ,u))
    (fun s u => morseTransformedAmplitude a y f d.U s (δ,u))
    d.D B d.Cw h τ d.R d.S J ep en d.D_pos.le hB.le d.Cw_pos.le hh hτ.1 hτR' hτS
    (d.phase_diff δ hδ) (fun s _ => d.pre_diff δ hδ s)
    (fun s _ => (d.post_diff δ hδ s).mono Metric.ball_subset_closedBall)
    (d.U_diff δ hδ) (d.maps δ hδ)
    (fun u hu => ⟨d.quadratic δ hδ u hu, fun s _ => d.transform δ hδ s u hu⟩)
    (fun s _ u hu => hstrong δ hδ s u (Metric.ball_subset_closedBall hu)) hwin hpq4 hnq4
    (by dsimp [ep,en]; linarith) (by rw [heP]; exact hp) (by rw [heN]; exact hn)
    (by rw [heP]; exact hUp) (by rw [heN]; exact hUn)
  have hg := hgauss (fun s u => morseTransformedAmplitude a y f d.U s (δ,u))
    (d.post_diff δ hδ) (hstrong δ hδ) h hhg J K hKJ hwin hK
  rw [gaussian_polynomial_amplitudes_regroup] at hg
  have hphase : -(h / 4) * τ ^ 2 = -b * h := by dsimp [b]; ring
  rw [hphase] at hconnector
  have hsqrt := linear_sqrt_exponential_bound b h hb hh1
  have hexp := exp_neg_linear_gevrey_one_bound (b / 2) h (half_pos hb) hh (K + 1)
  have hcost : 4 * d.D * d.Cw * Real.sqrt h * τ ^ 2 * Real.exp (-b * h) ≤
      Q * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) := by
    calc
      _ = (4 * d.D * d.Cw * τ ^ 2) * (Real.sqrt h * Real.exp (-b * h)) := by ring
      _ ≤ (4 * d.D * d.Cw * τ ^ 2) * ((2 / b) * Real.exp (-(b / 2) * h)) := by gcongr
      _ = Q * Real.exp (-(b / 2) * h) := by dsimp [Q]; ring
      _ ≤ Q * ((b / 2)⁻¹ ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left hexp hQ
      _ ≤ _ := by gcongr
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hconnector.trans hcost) hg) |>.trans
  calc
    _ ≤ Q * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) +
        Ag * E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by gcongr
    _ = (Ag + Q) * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) := by ring
    _ ≤ _ := by
      have hle : Ag + Q ≤ A := by dsimp [A]; linarith
      have hz : 0 ≤ E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by positivity
      convert mul_le_mul_of_nonneg_right hle hz using 1; ring

end WP.Analysis.V5
