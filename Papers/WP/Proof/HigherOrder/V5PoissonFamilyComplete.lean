import Papers.WP.Proof.HigherOrder.V5CompleteOrdinaryPoissonFamily
import Papers.WP.Proof.HigherOrder.V5EndpointCoefficientExtension
import Papers.WP.Proof.HigherOrder.V5PoissonFamilyNormalizedExpansion
import Papers.WP.Proof.HigherOrder.V5ExtractionOrderControl

set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining
open scoped Topology

theorem poisson_side_gevrey_one_family_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc x Q : ℂ → ℂ)
      (Z : ℂ × ℂ → ℂ) (R rsrc ν0 ηY Cfe Bfe Camp C B κ H : ℝ),
      MarkedGevreyOneFamily P p Ω L Cfe Bfe ∧
      OrdinaryOriginPhaseData p S Bc x Q Z R rsrc ∧
      0 < ν0 ∧ ν0 < R ∧ 0 < ηY ∧ ηY < y₀ ∧
      0 < Camp ∧ 0 < C ∧ 0 < B ∧ 0 < κ ∧ 0 < H ∧ κ*Bfe < 1/2 ∧
      (∀ s, AnalyticOnNhd ℂ (originMarkedAmplitude P p s Bc L) (Metric.ball 0 rsrc)) ∧
      (∀ s t, t ∈ Ico (0 : ℝ) rsrc →
        originMarkedAmplitude P p s Bc L (t : ℂ) =
          (extractionB p t*markedCoefficient P p s (inverseY t) : ℂ)) ∧
      (∀ s, AnalyticOnNhd ℂ (originPoissonAmplitude P p s Bc L Z)
        (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ s v, v ∈ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R →
        ‖originPoissonAmplitude P p s Bc L Z v‖ ≤ Camp*Bfe^s*(s.factorial : ℝ)) ∧
      (∀ ν ∈ Ioo (0 : ℝ) ν0,
        x (ν : ℂ) = (XR (densityY (2*ν)) : ℂ) ∧
        poissonLeadingAmplitude P p Bc L Z ν =
          (extractionB p (XR (densityY (2*ν)))*
            Real.sqrt (ν/euler Psi (XR (densityY (2*ν)))) : ℂ)) ∧
      poissonLeadingAmplitude P p Bc L Z 0 = 1 ∧
      (∀ ν : ℂ, ‖ν‖ < ν0 → 1/2 ≤ ‖poissonLeadingAmplitude P p Bc L Z ν‖) ∧
      let f := fun s => originPoissonAmplitude P p s Bc L Z
      (∀ j ν, ‖ν‖ < ν0 → normalizedPoissonFamilyCoefficient f j ν =
        (poissonLeadingAmplitude P p Bc L Z ν)⁻¹*
          ∑ s ∈ Finset.range (j+1), poissonCentralAmplitude (f s) (j-s) ν) ∧
      (∀ j, AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient f j) (Metric.ball 0 ν0)) ∧
      (∀ j ν, ‖ν‖ < ν0 →
        ‖normalizedPoissonFamilyCoefficient f j ν‖ ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∀ j, normalizedPoissonFamilyCoefficient f j 0 = (markedCoefficient P p j 0 : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ < ηY → ‖originPoissonParameter S z‖ < ν0) ∧
      (∀ j, AnalyticOnNhd ℂ (originExtractedCoefficientFamily P p S Bc L Z j)
        (Metric.ball 0 ηY)) ∧
      (∀ j z, ‖z‖ < ηY →
        ‖originExtractedCoefficientFamily P p S Bc L Z j z‖ ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∀ j, originExtractedCoefficientFamily P p S Bc L Z j 0 =
        (markedCoefficient P p j 0 : ℂ)) ∧
      (∀ Y ∈ Icc (0 : ℝ) ηY, originPoissonParameter S Y = (density Y/2 : ℂ)) ∧
      (∀ h : ℝ, H ≤ h → Bfe*((⌊κ*h⌋₊ : ℝ)+1)/h < 1/2 ∧
        ∀ k K : ℕ, (k : ℝ)/h ≤ ν0 → K < ⌊κ*h⌋₊ → (K : ℝ) ≤ h/2 →
        ‖poissonFamilyOperator f ⌊κ*h⌋₊ h k/poissonLeadingAmplitude P p Bc L Z ((k : ℝ)/h)-
          ∑ j ∈ Finset.range (K+1), (h : ℂ)⁻¹^j*
            normalizedPoissonFamilyCoefficient f j ((k : ℝ)/h)‖ ≤
              C*B^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
      (∀ s (h : ℂ) (k : ℕ), h ≠ 0 → ‖(k : ℂ)/h‖ < R →
        WP.coeff (fun z => Complex.exp (h*S z)*originMarkedAmplitude P p s Bc L z) k =
          Complex.exp (h*(S (x ((k : ℂ)/h))-(k : ℂ)/h+
            (k : ℂ)/h*Complex.log (Q ((k : ℂ)/h))))*
          WP.coeff (fun u => Complex.exp (h*u)*f s (u,(k : ℂ)/h)) k) := by
  obtain ⟨Ω,L,Cfe,Bfe,hfamily,_hL0⟩ := actual_normalized_marked_gevrey_one_family P p hp
  obtain ⟨S,Bc,x,Q,Z,R,rsrc,Camp,hordinary,hCamp,hAmp,hAmpR,hfa,hfb,hlead,hfzero,hterms⟩ :=
    complete_ordinary_poisson_family P p Ω L Cfe Bfe hfamily
  have hfamily0 := hfamily
  have hordinary0 := hordinary
  obtain ⟨_hΩ,_hcover,_hCfe,hBfe,_hLa,_hL0Ω,hLr,_hLb⟩ := hfamily
  obtain ⟨hR,hrsrc,_hrsrcx,hSa,_hBca,_hxa,_hQa,_hZa,_hqa,_hS0,_hSd,hBc0,_hx0,_hxd,_hQ0,
    hphysical,_haxis,hphase⟩ := hordinary
  have hS : AnalyticAt ℂ S 0 := hSa 0 (Metric.mem_ball_self hrsrc)
  have hSr : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → S t = (extractionS t:ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hrsrc] with t ht ht0
    have hn : |t| < rsrc := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    exact (hphysical t ⟨ht0,(le_abs_self t).trans_lt hn⟩).1
  let f : ℕ → ℂ × ℂ → ℂ := fun s => originPoissonAmplitude P p s Bc L Z
  have hsub : Metric.ball (0:ℂ × ℂ) R ⊆ Metric.ball (0:ℂ) R ×ˢ Metric.ball (0:ℂ) R := by
    intro v hv
    have hn : ‖v‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hv
    have hm : max ‖v.1‖ ‖v.2‖ < R := by simpa only [Prod.norm_def] using hn
    exact ⟨by simpa only [Metric.mem_ball,dist_zero_right] using (max_lt_iff.mp hm).1,
      by simpa only [Metric.mem_ball,dist_zero_right] using (max_lt_iff.mp hm).2⟩
  have hf0 : f 0 (0,0) = 1 := hfzero
  obtain ⟨νe,C,B,hνe,hνeR,hC,hB,hunit,hcoef,herror⟩ :=
    normalizedPoissonFamilyOperator_uniform_gevrey_one_expansion f R Camp Bfe hR hCamp hBfe
      (fun s => (hfa s).mono hsub) (fun s v hv => hfb s v (hsub hv)) hf0
  obtain ⟨rl,hrl,hleadball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlead)
  let ν0 : ℝ := min (νe/2) (rl/2)
  have hν0 : 0 < ν0 := lt_min (half_pos hνe) (half_pos hrl)
  have hν0e : ν0 < νe := (min_le_left _ _).trans_lt (half_lt_self hνe)
  have hν0l : ν0 < rl := (min_le_right _ _).trans_lt (half_lt_self hrl)
  have hcoeff : ∀ j, AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient f j) (Metric.ball 0 ν0) ∧
      ∀ ν : ℂ, ‖ν‖ < ν0 → ‖normalizedPoissonFamilyCoefficient f j ν‖ ≤ C*B^j*(j.factorial:ℝ) := by
    intro j
    exact ⟨(hcoef j).1.mono (Metric.ball_subset_ball hν0e.le),fun ν hν => (hcoef j).2 ν (hν.trans hν0e)⟩
  have hzero : ∀ j, normalizedPoissonFamilyCoefficient f j 0 = (markedCoefficient P p j 0:ℂ) := by
    intro j
    rw [normalizedPoissonFamilyCoefficient_at_zero f hf0]
    have hZ0 : Z 0 = 0 := by simpa only [Prod.zero_eq_mk] using (_haxis 0 (by simpa only [norm_zero] using hR)).2.2.2.1
    have hq0 : phaseQuotient Z 0 0 ≠ 0 :=
      (hphase 0 0 (by simpa only [norm_zero] using hR) (by simpa only [norm_zero] using hR)).1
    exact originPoissonAmplitude_at_origin P p j Bc L Z hBc0
      (by simpa only [Complex.ofReal_zero] using hLr j 0 ⟨le_rfl,y₀_pos.le⟩) hZ0 hq0
  obtain ⟨η1,hη1,hη1y,hparameter,hparameterfamily,hparameterzero,_hparametertrace⟩ :=
    originExtractedCoefficientFamily_parameter_gevrey_one_extension P p S Bc L Z ν0 C B hν0 hS hSr hcoeff hzero
  obtain ⟨rt,hrt,hreal⟩ := Metric.eventually_nhds_iff.mp (originPoissonParameter_real_germ S hS hSr)
  let ηY : ℝ := min η1 (rt/2)
  have hηY : 0 < ηY := lt_min hη1 (half_pos hrt)
  have hηY1 : ηY ≤ η1 := min_le_left _ _
  have hηYt : ηY < rt := (min_le_right _ _).trans_lt (half_lt_self hrt)
  obtain ⟨κ,H,hκ,hκcap,hH,hbudget⟩ := WP.Analysis.V5.linear_source_budget (2*Bfe) (1/(8*Bfe))
    (by positivity) (by positivity)
  have hκB : κ*Bfe < 1/2 := by
    have he := (le_div_iff₀ (by positivity : (0:ℝ)<8*Bfe)).mp hκcap
    nlinarith
  refine ⟨Ω,L,S,Bc,x,Q,Z,R,rsrc,ν0,ηY,Cfe,Bfe,Camp,C,B,κ,H,
    hfamily0,hordinary0,hν0,hν0e.trans hνeR,hηY,hηY1.trans_lt hη1y,
    hCamp,hC,hB,hκ,hH,hκB,hAmp,?_,hfa,hfb,?_,hfzero,?_,?_,?_,?_,hzero,?_,?_,?_,?_,?_,?_,hterms⟩
  · intro s t ht
    simpa only [Complex.ofReal_mul] using hAmpR s t ⟨ht.1,ht.2.le⟩
  · intro ν hν
    simpa only [Complex.ofReal_mul] using hleadball (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hν.1];exact hν.2.trans hν0l) hν.1.le hν.1
  · intro ν hν
    simpa only [poissonFamilyCoefficient_zero,f,poissonLeadingAmplitude] using hunit ν (hν.trans hν0e).le
  · intro j ν _hν
    unfold normalizedPoissonFamilyCoefficient
    rw [poissonFamilyCoefficient_zero]
    unfold poissonFamilyCoefficient poissonLeadingAmplitude
    ring
  · intro j
    exact (hcoeff j).1
  · intro j ν hν
    exact (hcoeff j).2 ν hν
  · intro z hz
    exact hparameter z (hz.le.trans hηY1)
  · intro j
    exact (hparameterfamily j).1.mono (Metric.ball_subset_ball hηY1)
  · intro j z hz
    exact (hparameterfamily j).2 z (hz.le.trans hηY1)
  · exact hparameterzero
  · intro Y hY
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using hreal (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hY.1];exact hY.2.trans_lt hηYt)
      ⟨hY.1,hY.2.trans (hηY1.trans hη1y.le)⟩
  · intro h hh
    have hhp : 0 < h := hH.trans_le hh
    have hbudget' := (hbudget h hh).1
    have hstrict : Bfe*((⌊κ*h⌋₊:ℝ)+1)/h < 1/2 := by
      have he : (2*Bfe)*((⌊κ*h⌋₊:ℝ)+1)/h = 2*(Bfe*((⌊κ*h⌋₊:ℝ)+1)/h) := by ring
      rw [he] at hbudget'
      linarith
    refine ⟨hstrict,?_⟩
    intro k K hν hKJ hKh
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,poissonFamilyCoefficient_zero,poissonLeadingAmplitude,f] using
      herror h k K ⌊κ*h⌋₊ hhp (hν.trans hν0e.le) hKh (Nat.le_of_lt hKJ) hstrict.le

end WP.HigherOrder.V5
