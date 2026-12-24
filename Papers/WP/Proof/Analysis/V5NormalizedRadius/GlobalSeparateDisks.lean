import Papers.WP.Proof.Analysis.V5NormalizedRadius.NoncriticalSharedRadius
import Papers.WP.Proof.Analysis.V5NormalizedRadius.CriticalSeparateTraces
import Papers.WP.Proof.Analysis.V5NormalizedRadius.VarianceRadiusScale

/-! The actual separate phase and log-amplitude have one common physical disk,
with a factor-two margin for Cauchy estimates, over the full open saddle range. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

lemma noncritical_marked_radius (p : ℕ) (b : ℝ) (hb : 0 < b) (hbc : b < xCritical) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x ∈ Ioc (0:ℝ) b,
      ∃ φ ψ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (Metric.closedBall 0 (2*r)) ∧
        AnalyticOnNhd ℂ ψ (Metric.closedBall 0 (2*r)) ∧
        (∀ s : ℝ, |s| ≤ 2*r →
          φ s=((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) ∧
          ψ s=((Real.log (extractionB p (x*Real.exp s))-Real.log (extractionB p x):ℝ):ℂ)) ∧
        ∀ z : ℂ, ‖z‖ ≤ 2*r → ‖φ z‖+‖ψ z‖ ≤ C*x := by
  obtain ⟨r,C,hr,hC,hdata⟩ := noncritical_shared_radius b hb hbc
  refine ⟨r,((p:ℝ)+1)*C,hr,by positivity,?_⟩
  intro x hx
  obtain ⟨φ,U,V,hφ,hU,hV,htrace,hbound⟩ := hdata x hx
  let ψ : ℂ → ℂ := fun z => ((p:ℂ)/2)*U z+(1/2:ℂ)*V z
  refine ⟨φ,ψ,hφ,fun z hz => (analyticAt_const.mul (hU z hz)).add (analyticAt_const.mul (hV z hz)),?_,?_⟩
  · intro s hs
    obtain ⟨ht,hφs,hUs,hVs⟩ := htrace s hs
    refine ⟨hφs,?_⟩
    dsimp only [ψ]
    rw [hUs,hVs,log_amplitude_affine p _ ⟨ht.1.le,ht.2⟩,
      log_amplitude_affine p x ⟨hx.1.le,hx.2.trans_lt hbc⟩]
    push_cast
    ring
  · intro z hz
    have he := norm_add_le (((p:ℂ)/2)*U z) ((1/2:ℂ)*V z)
    have hn : ‖ψ z‖ ≤ ((p:ℝ)/2)*‖U z‖+(1/2:ℝ)*‖V z‖ := by
      convert! he using 1; norm_num [norm_mul,norm_div]
    have hbnd := hbound z hz
    have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
    have hpU := mul_nonneg (show 0 ≤ (p:ℝ)+1-(p:ℝ)/2 by linarith) (norm_nonneg (U z))
    have hpV := mul_nonneg (show 0 ≤ (p:ℝ)+1-(1/2:ℝ) by linarith) (norm_nonneg (V z))
    have hpφ := mul_nonneg hp (norm_nonneg (φ z))
    have he' := mul_le_mul_of_nonneg_left hbnd (show 0 ≤ (p:ℝ)+1 by positivity)
    nlinarith only [hn,hpU,hpV,hpφ,he']

lemma global_separate_disks (p : ℕ) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 0 < A ∧ ∀ x ∈ Ioo (0:ℝ) xCritical,
      let ρ := c₀*min 1 (1-x/xCritical)
      ∃ φ ψ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (Metric.closedBall 0 (2*ρ)) ∧
        AnalyticOnNhd ℂ ψ (Metric.closedBall 0 (2*ρ)) ∧
        (∀ s : ℝ, |s| ≤ 2*ρ →
          φ s=((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) ∧
          ψ s=((Real.log (extractionB p (x*Real.exp s))-Real.log (extractionB p x):ℝ):ℂ)) ∧
        ∀ z : ℂ, ‖z‖ ≤ 2*ρ → ‖φ z‖+‖ψ z‖ ≤ A*x := by
  obtain ⟨rc,Cc,hrc,hrcy,hCc,hcritical⟩ := critical_normalized_trace_bounds p
  let b : ℝ := XR (y₀-rc/2)
  have hYb : y₀-rc/2 ∈ Ioo (0:ℝ) y₀ := ⟨by linarith,by linarith⟩
  have hb : 0 < b := by
    simpa only [b,XR_zero] using XR_strictMonoOn y₀_pos.le hYb.2.le hYb.1
  have hbc : b < xCritical := XR_strictMonoOn hYb.2.le (le_refl y₀) hYb.2
  obtain ⟨rn,Cn,hrn,hCn,hnoncritical⟩ := noncritical_marked_radius p b hb hbc
  obtain ⟨a,B,ha,hB,hvar⟩ := varianceScale_global_bounds
  let K : ℝ := Real.sqrt (B*xCritical)
  have hK : 0 < K := Real.sqrt_pos.mpr (mul_pos hB critical_x_pos)
  let c₀ : ℝ := min rn (rc/K)
  have hc₀ : 0 < c₀ := lt_min hrn (div_pos hrc hK)
  have hc₀n : c₀ ≤ rn := min_le_left _ _
  have hc₀c : c₀*K ≤ rc := (le_div_iff₀ hK).mp (min_le_right _ _)
  let A : ℝ := max Cn (Cc/b)
  have hA : 0 < A := hCn.trans_le (le_max_left _ _)
  refine ⟨c₀,A,hc₀,hA,?_⟩
  intro x hx
  dsimp only
  let ε : ℝ := 1-x/xCritical
  let ρ : ℝ := c₀*min 1 ε
  have hε : 0 < ε := critical_gap_pos x hx.2
  have hε1 : ε ≤ 1 := by dsimp [ε];have he := div_nonneg hx.1.le critical_x_pos.le;linarith
  have hρ : ρ=c₀*ε := by dsimp [ρ];rw [min_eq_right hε1]
  have hρpos : 0 < ρ := by rw [hρ];positivity
  by_cases hxb : x ≤ b
  · obtain ⟨φ,ψ,hφ,hψ,htrace,hbound⟩ := hnoncritical x ⟨hx.1,hxb⟩
    have hρn : ρ ≤ rn := by rw [hρ];exact (mul_le_of_le_one_right hc₀.le hε1).trans hc₀n
    have hsub : Metric.closedBall (0:ℂ) (2*ρ) ⊆ Metric.closedBall 0 (2*rn) := Metric.closedBall_subset_closedBall (by linarith)
    refine ⟨φ,ψ,hφ.mono hsub,hψ.mono hsub,fun s hs => htrace s (hs.trans (by linarith)),?_⟩
    intro z hz
    exact (hbound z (hz.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.1.le)
  · let δ : ℝ := y₀-inverseY x
    have hinv := inverseY_branch x ⟨hx.1.le,hx.2⟩
    have hδ : 0 < δ := by dsimp [δ];linarith only [hinv.1.2]
    have hδc : δ < rc := by
      by_contra he
      have hYle : inverseY x ≤ y₀-rc/2 := by dsimp [δ] at he;linarith
      have hXle : XR (inverseY x) ≤ b := XR_strictMonoOn.monotoneOn hinv.1.2.le hYb.2.le hYle
      rw [hinv.2] at hXle
      exact hxb hXle
    have hX : XR (y₀-δ)=x := by rw [show y₀-δ=inverseY x by dsimp [δ];ring];exact hinv.2
    obtain ⟨φc,ψc,hφc,hψc,htrace,hbound⟩ := hcritical δ ⟨hδ,hδc⟩
    rw [hX] at htrace
    let v : ℝ := euler Psi x
    have hv : 0 < v := mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have hscale : ε*Real.sqrt v ≤ K := by
      have hs := (hvar x hx).2
      have hsq : (ε*Real.sqrt v)^2 ≤ K^2 := by
        rw [mul_pow,Real.sq_sqrt hv.le,show K^2=B*xCritical by exact Real.sq_sqrt (mul_pos hB critical_x_pos).le]
        have he := mul_le_mul_of_nonneg_left hs hx.1.le
        have hxx := mul_le_mul_of_nonneg_left hx.2.le hB.le
        dsimp only [varianceScale] at he
        dsimp only [v,euler,ε]
        nlinarith only [he,hxx]
      nlinarith only [hsq,mul_pos hε hsv,hK]
    have hρc : ρ*Real.sqrt v ≤ rc := by
      rw [hρ]
      calc
        _ = c₀*(ε*Real.sqrt v) := by ring
        _ ≤ c₀*K := mul_le_mul_of_nonneg_left hscale hc₀.le
        _ ≤ rc := hc₀c
    let φ : ℂ → ℂ := fun s => φc (s*(Real.sqrt v:ℂ))
    let ψ : ℂ → ℂ := fun s => ψc (s*(Real.sqrt v:ℂ))
    have hnorm (s : ℂ) : ‖s*(Real.sqrt v:ℂ)‖=‖s‖*Real.sqrt v := by rw [norm_mul,Complex.norm_of_nonneg hsv.le]
    have ha (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 (2*rc))) :
        AnalyticOnNhd ℂ (fun s : ℂ => F (s*(Real.sqrt v:ℂ))) (Metric.closedBall 0 (2*ρ)) := by
      intro s hs
      have hn : ‖s‖ ≤ 2*ρ := by simpa only [Metric.mem_closedBall,dist_zero_right] using hs
      apply (hF _ ?_).comp (analyticAt_id.mul analyticAt_const)
      change s*(Real.sqrt v:ℂ) ∈ Metric.closedBall 0 (2*rc)
      rw [Metric.mem_closedBall,dist_zero_right,hnorm]
      nlinarith only [mul_le_mul_of_nonneg_right hn hsv.le,hρc]
    refine ⟨φ,ψ,ha φc hφc,ha ψc hψc,?_,?_⟩
    · intro s hs
      have hw : |s*Real.sqrt v| ≤ 2*rc := by
        rw [abs_mul,abs_of_pos hsv]
        nlinarith only [mul_le_mul_of_nonneg_right hs hsv.le,hρc]
      have he := htrace (s*Real.sqrt v) hw
      dsimp only [v] at he
      rw [mul_div_cancel_right₀ s hsv.ne'] at he
      simpa only [φ,ψ,Complex.ofReal_mul] using he.2
    · intro z hz
      have hz' : ‖z*(Real.sqrt v:ℂ)‖ ≤ 2*rc := by
        rw [hnorm]
        nlinarith only [mul_le_mul_of_nonneg_right hz hsv.le,hρc]
      apply (hbound _ hz').trans
      have hfrac : Cc ≤ (Cc/b)*x := by
        have he := mul_le_mul_of_nonneg_left (le_of_not_ge hxb) (div_pos hCc hb).le
        simpa only [div_mul_cancel₀ _ hb.ne'] using he
      exact hfrac.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.1.le)

end WP.V5.Stage1.NormalizedRadius
