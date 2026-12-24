import Papers.WP.Proof.HigherOrder.V5SourceJointTiltComparison
import Papers.WP.Proof.Volumes.CriticalFourierGeometry

set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_centered_norm_fourier (P : PsiTheory) (g p k : ℕ) (x σ t : ℝ) :
    ‖sourceCentered (sourceMarkedFunction P g p) x σ k ((t:ℂ)*Complex.I)‖ =
      ‖markedPGF P g p x (Complex.exp ((t/σ:ℝ)*Complex.I))‖ := by
  have he : ‖Complex.exp (-(k:ℂ)*((t:ℂ)*Complex.I)/(σ:ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp only [Complex.div_ofReal_re,Complex.mul_re,Complex.mul_im,Complex.neg_re,
      Complex.neg_im,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,
      sub_zero,neg_zero,zero_div,Real.exp_zero]
  have ht : ((t:ℂ)*Complex.I)/(σ:ℂ) = ((t/σ:ℝ):ℂ)*Complex.I := by push_cast;ring
  unfold sourceCentered sourceMarkedFunction markedPGF
  rw [norm_div,norm_mul,he,one_mul,ht,norm_div]

lemma source_variance_sqrt_lower (p : ℕ) (hp : 1 ≤ p) (η : ℝ) (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
      η ≤ Psi x → b*Real.sqrt h ≤ Real.sqrt (h*euler Psi x) := by
  obtain ⟨c0,cN,_D,hc0,hcN,_hD,hNR⟩ := WP.V5.Task2.HigherOrder.normalized_radius p hp
  let b : ℝ := cN*Real.sqrt (min 1 η)/c0
  have hm : 0 < min (1:ℝ) η := lt_min zero_lt_one hη
  have hb : 0 < b := by dsimp only [b];positivity
  refine ⟨b,hb,?_⟩
  intro h hh x hx hmean
  have hh0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1).trans hh
  obtain ⟨_φ,_ψ,_hφ,_hψ,_htrace,_hbound,hscale⟩ := (hNR x hx).1
  have he := (hscale h hh).1
  have hρ : c0*min 1 (1-x/xCritical) ≤ c0 := by
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hc0.le).trans_eq (mul_one _)
  have hσ : 0 ≤ Real.sqrt (h*euler Psi x) := Real.sqrt_nonneg _
  have hlower : min 1 η*h ≤ min h (h*Psi x) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hh0).trans_eq (one_mul _)
    · calc
        _ ≤ η*h := mul_le_mul_of_nonneg_right (min_le_right _ _) hh0
        _ ≤ h*Psi x := by nlinarith [mul_le_mul_of_nonneg_left hmean hh0]
  have hlow : cN*Real.sqrt (min 1 η)*Real.sqrt h ≤ Real.sqrt (h*euler Psi x)*c0 := by
    rw [mul_assoc,←Real.sqrt_mul hm.le]
    exact ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlower) hcN.le).trans he).trans
      (mul_le_mul_of_nonneg_left hρ hσ)
  dsimp only [b]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hc0).mpr hlow

/-- The actual coefficient-law tail is transferred to the centered source,
with one window below the given central window and below its true period. -/
lemma actual_source_linear_fourier_tail (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (η τ0 : ℝ) (hη : 0 < η) (hτ0 : 0 < τ0) :
    ∃ τ a C H : ℝ, 0 < τ ∧ τ ≤ τ0 ∧ 0 < a ∧ 0 < C ∧ 1 < H ∧
      ∀ g : ℕ, Stable g p → H ≤ (complexity g p:ℝ) → ∀ k : ℕ,
      η*(complexity g p:ℝ) ≤ (k:ℝ) → ∀ x ∈ Ioo (0:ℝ) xCritical,
      (k:ℝ) = (complexity g p:ℝ)*Psi x →
        let h : ℝ := complexity g p
        let σ := Real.sqrt (h*euler Psi x)
        let T := τ*Real.sqrt h
        1 ≤ T ∧ T < Real.pi*σ ∧
        (∫ t : ℝ in {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ},
          ‖sourceCentered (sourceMarkedFunction P g p) x σ k ((t:ℂ)*Complex.I)‖) ≤ C*Real.exp (-a*h) := by
  obtain ⟨c0,c1,C,M0,hc0,hc1,hC,hM0,htail⟩ := WP.V5.Task2.HigherOrder.integrated_characteristic_tail P p hp
  obtain ⟨b,hb,hvar⟩ := source_variance_sqrt_lower p hp η hη
  let μ : ℝ := min 1 η
  have hμ : 0 < μ := lt_min zero_lt_one hη
  let τ : ℝ := min τ0 (min (c1*Real.sqrt μ/2) (Real.pi*b/2))
  have hτ : 0 < τ := lt_min hτ0 (lt_min (by positivity) (by positivity))
  have hτ0' : τ ≤ τ0 := min_le_left _ _
  have hτ1 : τ ≤ c1*Real.sqrt μ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτb : τ ≤ Real.pi*b/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlim : Tendsto (fun h : ℝ => τ*Real.sqrt h) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop hτ
  obtain ⟨HT,hHT⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop 1)
  let H : ℝ := max 2 (max HT (M0/μ))
  let a : ℝ := min (c0*τ^2) c0
  have ha : 0 < a := lt_min (mul_pos hc0 (sq_pos_of_pos hτ)) hc0
  have hH : 1 < H := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨τ,a,2*C,H,hτ,hτ0',ha,by positivity,hH,?_⟩
  intro g hs hg k hk x hx hroot
  dsimp only
  let h : ℝ := complexity g p
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  let T : ℝ := τ*Real.sqrt h
  have hh1 : 1 ≤ h := (by norm_num : (1:ℝ)≤2).trans ((le_max_left _ _).trans hg)
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hT : 0 < T := mul_pos hτ (Real.sqrt_pos.mpr hh)
  have hT1 : 1 ≤ T := hHT h (((le_max_left _ _).trans (le_max_right _ _)).trans hg)
  have hmean : η ≤ Psi x := by rw [hroot] at hk;nlinarith
  have hvs := hvar h hh1 x hx hmean
  have hperiod : T < Real.pi*σ := by
    have ht := mul_le_mul_of_nonneg_right hτb (Real.sqrt_nonneg h)
    have hv := mul_le_mul_of_nonneg_left hvs Real.pi_pos.le
    dsimp only [T,σ] at *
    nlinarith
  have hml : μ*h ≤ min h (k:ℝ) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le).trans_eq (one_mul _)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le).trans hk
  have hM : M0 ≤ min h (h*Psi x) := by
    rw [←hroot]
    apply le_trans _ hml
    have ht : M0/μ ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hg
    simpa only [mul_comm] using (div_le_iff₀ hμ).mp ht
  have hTradius : T ≤ c1*Real.sqrt (min h (h*Psi x)) := by
    rw [←hroot]
    calc
      _ ≤ c1*Real.sqrt μ*Real.sqrt h := by dsimp only [T];nlinarith [Real.sqrt_nonneg h]
      _ = c1*Real.sqrt (μ*h) := by rw [Real.sqrt_mul hμ.le];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hml) hc1.le
  have he := htail g hs x hx hM T hT1 hTradius
  have he' : (∫ t : ℝ in {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ},
      ‖sourceCentered (sourceMarkedFunction P g p) x σ k ((t:ℂ)*Complex.I)‖) ≤
      C*Real.exp (-c0*T^2)+C*Real.exp (-c0*h) := by
    simpa only [source_centered_norm_fourier] using he
  refine ⟨hT1,hperiod,he'.trans ?_⟩
  have hsquare : T^2=τ^2*h := by dsimp only [T];rw [mul_pow,Real.sq_sqrt hh.le]
  have ha1 : a ≤ c0*τ^2 := min_le_left _ _
  have ha2 : a ≤ c0 := min_le_right _ _
  have he1 : Real.exp (-c0*T^2) ≤ Real.exp (-a*h) := by
    apply Real.exp_le_exp.mpr
    rw [hsquare]
    nlinarith [mul_le_mul_of_nonneg_right ha1 hh.le]
  have he2 : Real.exp (-c0*h) ≤ Real.exp (-a*h) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ha2 hh.le])
  have ht := add_le_add (mul_le_mul_of_nonneg_left he1 hC.le) (mul_le_mul_of_nonneg_left he2 hC.le)
  nlinarith

end WP.HigherOrder.V5
