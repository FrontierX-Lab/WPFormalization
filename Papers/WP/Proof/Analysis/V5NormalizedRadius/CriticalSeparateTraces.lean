import Papers.WP.Proof.Analysis.V5NormalizedRadius.CriticalPFreeTrace
import Papers.WP.Proof.Volumes.CriticalModelTrace
import Papers.WP.Proof.HigherOrder.FirstExtractedLogB

/-! Separate actual action and log-amplitude on the common critical relative-
inverse disk. The marking number is fixed before the constants, as in CE2.
The numerical theory is used only in the already proved P-free tilt lemma. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

lemma critical_normalized_trace_bounds (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ r < y₀ ∧ 0 < C ∧ ∀ δ ∈ Ioo (0:ℝ) r,
      let x := XR (y₀-δ)
      let v := euler Psi x
      ∃ φ ψ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (Metric.closedBall 0 (2*r)) ∧
        AnalyticOnNhd ℂ ψ (Metric.closedBall 0 (2*r)) ∧
        (∀ w : ℝ, |w| ≤ 2*r →
          x*Real.exp (w/Real.sqrt v) ∈ Ioo (0:ℝ) xCritical ∧
          φ w = ((extractionS (x*Real.exp (w/Real.sqrt v))-extractionS x-
            Psi x*(w/Real.sqrt v):ℝ):ℂ) ∧
          ψ w = ((Real.log (extractionB p (x*Real.exp (w/Real.sqrt v)))-
            Real.log (extractionB p x):ℝ):ℂ)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 2*r → ‖φ z‖+‖ψ z‖ ≤ C) := by
  obtain ⟨d⟩ := exists_criticalGaussianCoordinateData
  obtain ⟨Q,hQa,hQ0,hQphys⟩ := exists_criticalThetaUnit
  let F : ℂ × ℂ → ℂ := d.kernel.centeredPhase d.L d.q
  let B : ℂ → ℂ := d.kernel.logExtractionBUnit Q p
  let J : ℂ × ℂ → ℂ := fun q => ((p:ℂ)/2)*Complex.log (d.q q)+B (q.1*d.q q)-B q.1
  have hF : AnalyticAt ℂ F (0,0) :=
    d.kernel.centeredPhase_analytic d.L d.q d.L_analytic d.q_analytic d.q_zero
  have hB : AnalyticAt ℂ B 0 := d.kernel.logExtractionBUnit_analytic Q hQa hQ0 p
  have hqplane : d.q (0,0) ∈ Complex.slitPlane := by rw [d.q_zero];simp
  have harg : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1*d.q q) (0,0) := analyticAt_fst.mul d.q_analytic
  have hJ : AnalyticAt ℂ J (0,0) := by
    have hBt : AnalyticAt ℂ (fun q : ℂ × ℂ => B (q.1*d.q q)) (0,0) :=
      hB.comp_of_eq harg (by simp)
    exact ((analyticAt_const.mul ((analyticAt_clog hqplane).comp d.q_analytic)).add hBt).sub
      (hB.comp (x := ((0,0):ℂ × ℂ)) analyticAt_fst)
  let C : ℝ := ‖F (0,0)‖+‖J (0,0)‖+1
  have hC : 0 < C := by dsimp [C];positivity
  have hn : ∀ᶠ q : ℂ × ℂ in 𝓝 (0,0), ‖F q‖+‖J q‖ < C := by
    exact (hF.continuousAt.norm.add hJ.continuousAt.norm).eventually
      (eventually_lt_nhds (show ‖F (0,0)‖+‖J (0,0)‖ < C by dsimp [C];linarith))
  obtain ⟨Rf,hRf,hgood⟩ := Metric.eventually_nhds_iff.mp
    (hF.eventually_analyticAt.and (hJ.eventually_analyticAt.and hn))
  obtain ⟨Rt,hRt,hRty,htilt⟩ := critical_real_tilt_parameters d
  obtain ⟨Ra,hRa,_,_,hmean,hphase⟩ := d.physical_amplitude_phase_neighborhood Q p hQphys
  obtain ⟨Rb,hRb,hlogB⟩ := Metric.eventually_nhds_iff.mp (d.kernel.logExtractionBUnit_physical Q hQphys p)
  let r : ℝ := min (Rt/4) (min (Ra/4) (min (Rb/4) (Rf/4)))
  have hr : 0 < r := by dsimp [r];positivity
  have hrRt : r ≤ Rt/4 := min_le_left _ _
  have hrRa : r ≤ Ra/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrRb : r ≤ Rb/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrRf : r ≤ Rf/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpoint (δ : ℝ) (hδ : δ ∈ Ioo (0:ℝ) r) (u : ℂ) (hu : ‖u‖ ≤ 2*r) :
      AnalyticAt ℂ F ((δ:ℂ),u) ∧ AnalyticAt ℂ J ((δ:ℂ),u) ∧
        ‖F ((δ:ℂ),u)‖+‖J ((δ:ℂ),u)‖ < C := by
    apply hgood
    rw [Prod.dist_eq,dist_zero_right,dist_zero_right,Complex.norm_of_nonneg hδ.1.le,max_lt_iff]
    constructor <;> linarith only [hδ.2,hu,hrRf,hRf]
  refine ⟨r,C,hr,by linarith,hC,?_⟩
  intro δ hδ
  dsimp only
  let x : ℝ := XR (y₀-δ)
  let v : ℝ := euler Psi x
  let φ : ℂ → ℂ := fun z => F ((δ:ℂ),-Complex.I*z)
  let ψ : ℂ → ℂ := fun z => J ((δ:ℂ),-Complex.I*z)
  have hUnorm (z : ℂ) : ‖-Complex.I*z‖=‖z‖ := by simp
  have ha (K : ℂ × ℂ → ℂ)
      (hK : ∀ u : ℂ, ‖u‖ ≤ 2*r → AnalyticAt ℂ K ((δ:ℂ),u)) :
      AnalyticOnNhd ℂ (fun z : ℂ => K ((δ:ℂ),-Complex.I*z)) (Metric.closedBall 0 (2*r)) := by
    intro z hz
    have hz' : ‖z‖ ≤ 2*r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact (hK _ (by simpa only [hUnorm] using hz')).comp
      (f := fun z : ℂ => ((δ:ℂ),-Complex.I*z)) (x := z)
      (analyticAt_const.prod (analyticAt_const.mul analyticAt_id))
  refine ⟨φ,ψ,ha F (fun u hu => (hpoint δ hδ u hu).1),
    ha J (fun u hu => (hpoint δ hδ u hu).2.1),?_,?_⟩
  · intro w hw
    have hδt : δ ∈ Ioo (0:ℝ) Rt := ⟨hδ.1,by linarith only [hδ.2,hrRt,hRt]⟩
    have htw := htilt δ hδt 1 (by norm_num) w (by simpa only [Real.sqrt_one,mul_one] using
      (show |w| < Rt by linarith only [hw,hrRt,hRt]))
    dsimp only at htw
    simp only [Real.sqrt_one,Complex.ofReal_one,div_one,one_mul] at htw
    let xt : ℝ := x*Real.exp (w/Real.sqrt v)
    let ε : ℝ := y₀-inverseY xt
    change xt ∈ Ioo (0:ℝ) xCritical ∧ δ/2 ≤ ε ∧ ε ≤ 2*δ ∧
      (δ:ℂ)*d.q ((δ:ℂ),-Complex.I*(w:ℂ))=(ε:ℂ) at htw
    have hε : 0 < ε := by linarith only [htw.2.1,hδ.1]
    have hδa : δ ∈ Ioo (0:ℝ) Ra := ⟨hδ.1,by linarith only [hδ.2,hrRa,hRa]⟩
    have hεa : ε ∈ Ioo (0:ℝ) Ra := ⟨hε,by linarith only [htw.2.2.1,hδ.2,hrRa,hRa]⟩
    have hXR : XR (y₀-ε)=xt := by
      rw [show y₀-ε=inverseY xt by dsimp [ε];ring]
      exact (inverseY_branch xt ⟨htw.1.1.le,htw.1.2⟩).2
    have hphase' := d.kernel.centeredPhase_physical_at d.L d.q δ ε (-Complex.I*(w:ℂ))
      hδ.1 htw.2.2.2 (hphase δ hδa ε hεa)
    rw [hXR] at hphase'
    have hmean' : d.kernel.psiUnit (δ:ℂ)*d.L (δ:ℂ)=((Psi x/Real.sqrt v:ℝ):ℂ) := hmean δ hδa
    refine ⟨htw.1,?_,?_⟩
    · change F ((δ:ℂ),-Complex.I*(w:ℂ))=_
      dsimp only [F]
      rw [hphase']
      have he : Complex.I*d.kernel.psiUnit (δ:ℂ)*d.L (δ:ℂ)*(-Complex.I*(w:ℂ))=
          ((Psi x*(w/Real.sqrt v):ℝ):ℂ) := by
        calc
          _ = -(Complex.I^2)*(d.kernel.psiUnit (δ:ℂ)*d.L (δ:ℂ))*(w:ℂ) := by ring
          _ = _ := by rw [Complex.I_sq,hmean'];push_cast;ring
      rw [he]
      push_cast
      rfl
    · have hδb : dist δ 0 < Rb := by rw [Real.dist_eq,sub_zero,abs_of_pos hδ.1];linarith only [hδ.2,hrRb,hRb]
      have hεb : dist ε 0 < Rb := by rw [Real.dist_eq,sub_zero,abs_of_pos hε];linarith only [htw.2.2.1,hδ.2,hrRb,hRb]
      have hqval : d.q ((δ:ℂ),-Complex.I*(w:ℂ))=((ε/δ:ℝ):ℂ) := by
        rw [Complex.ofReal_div]
        apply (eq_div_iff (by exact_mod_cast hδ.1.ne' : (δ:ℂ)≠0)).mpr
        simpa only [mul_comm] using htw.2.2.2
      dsimp only [ψ,J]
      rw [htw.2.2.2,hqval,←Complex.ofReal_log (div_pos hε hδ.1).le]
      change ((p:ℂ)/2)*(Real.log (ε/δ):ℂ)+d.kernel.logExtractionBUnit Q p (ε:ℂ)-
        d.kernel.logExtractionBUnit Q p (δ:ℂ)=_
      rw [hlogB hεb hε,hlogB hδb hδ.1,hXR,Real.log_div hε.ne' hδ.1.ne']
      push_cast
      ring
  · intro z hz
    exact (hpoint δ hδ _ (by simpa only [hUnorm] using hz)).2.2.le

end WP.V5.Stage1.NormalizedRadius
