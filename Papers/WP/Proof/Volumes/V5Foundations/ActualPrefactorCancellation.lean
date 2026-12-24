import Papers.WP.Proof.Volumes.V5Foundations.ActualPrefactorModelDifferential
import Papers.WP.Proof.Volumes.V5Foundations.ActualAllMarkingTransport
import Papers.WP.Proof.Volumes.TransportPrimitive
/-! Full source PF11, including p=0 and the ordinary derivative at Y=0.
The refined cusp approximation itself gives the large-genus denominator
nonvanishing; no closed-volume/classical positivity input is required. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsPrefactorProof
open Set Filter
open scoped Topology

lemma markedF_nonzero_eventually_all_markings (P : PsiTheory) (p : ℕ) :
    ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Ico (0:ℝ) y₀,
      markedF P g p (XR Y) ≠ 0 := by
  obtain ⟨a,ha,hA⟩ := singleMarking_A_uniform_lower
  obtain ⟨K,hK,hboundK⟩ := dilaton_correction_abs_uniform p
  obtain ⟨c,hc,G,hcusp⟩ := refined_cusp_proof P p
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(K+c)/a+1)
  refine ⟨2+G+N,by omega,?_⟩
  intro g hg Y hY
  have hYc : Y ∈ Icc (0:ℝ) y₀ := ⟨hY.1,hY.2.le⟩
  have hs : Stable g p := by unfold Stable;omega
  let h : ℝ := complexity g p
  have hh : (1:ℝ) ≤ h := by dsimp only [h];exact_mod_cast (show 1 ≤ complexity g p by unfold complexity;omega)
  have hhp : 0 < h := by linarith
  have hNg : (N:ℝ) ≤ h := by dsimp only [h];exact_mod_cast (show N ≤ complexity g p by unfold complexity;omega)
  have hlarge : 2*(K+c)/a+1 < h := hN.trans_le hNg
  let u : ℝ := h*W P g p Y/W P g (p+1) Y
  have he : |u-A Y*(1-dilatonBeta p Y/h)| ≤ c/h^2 := hcusp g (by omega) Y hYc
  have hsmall : (K+c)/h ≤ a/2 := by
    apply (div_le_iff₀ hhp).2
    have hi := (div_lt_iff₀ ha).mp (show 2*(K+c)/a<h by linarith)
    nlinarith
  have hcdiv : c/h^2 ≤ c/h := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hhp) hhp).2
    have hi : h ≤ h^2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hi hc.le
  have hab : A Y*dilatonBeta p Y/h ≤ K/h :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans (hboundK Y hYc)) hhp.le
  have hu : a/2 ≤ u := by
    have hl := (abs_le.mp he).1
    have haY := hA Y hYc
    have halg : A Y*(1-dilatonBeta p Y/h)=A Y-A Y*dilatonBeta p Y/h := by ring
    rw [halg] at hl
    have hsum : K/h+c/h=(K+c)/h := by ring
    linarith
  have hup : 0 < u := (half_pos ha).trans_le hu
  have hWnext : 0 < W P g (p+1) Y :=
    W_pos P g (p+1) (by omega) (by unfold Stable;omega) Y hYc
  have hprod : 0 < h*W P g p Y := (div_pos_iff_of_pos_right hWnext).mp hup
  have hWp : 0 < W P g p Y := (mul_pos_iff_of_pos_left hhp).mp hprod
  rw [←string_flow_proof P g p hs Y hY]
  exact FoundationsTransportProof.shifted_ne_of_W_pos P g p Y hY hWp

lemma markedF_model_log_deriv_exact_all_markings (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Ico 0 y₀)
    (hne : markedF P g p (XR Y) ≠ 0) :
    deriv (fun t => Real.log (markedF P g p (XR t)/markedModel g p t)) Y =
      (A Y*r Y*deriv (fun t => Real.log (markedF P g p (XR t))) Y-
        ((complexity g p:ℝ)+transportBeta p Y))/(A Y*r Y) := by
  have hdF := markedF_parameter_hasDerivAt P g p Y hY
  have hF := hdF.log hne
  have hM := markedModel_log_hasDerivAt_physical g p hs Y hY
  have hMne := (markedModel_pos_parameter g p hs Y hY).ne'
  have he : (fun t => Real.log (markedF P g p (XR t)/markedModel g p t)) =ᶠ[𝓝 Y]
      (fun t => Real.log (markedF P g p (XR t))-Real.log (markedModel g p t)) := by
    filter_upwards [hdF.continuousAt.eventually_ne hne,
      (markedModel_continuousAt_physical g p Y hY).eventually_ne hMne] with t ht hm
    exact Real.log_div ht hm
  rw [((hF.sub hM).congr_of_eventuallyEq he).deriv,hF.deriv]
  field_simp [(Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩).ne',(r_pos Y hY).ne']

theorem prefactor_transport_cancellation_proved (P : PsiTheory) :
    (∀ p : ℕ, ∀ Y ∈ Ico (0:ℝ) y₀,
      transportBeta p Y/(A Y*r Y) =
        (1/2:ℝ)*deriv (fun t => Real.log (A t*Theta t)) Y +
          (p:ℝ)/2*deriv (fun t => Real.log (r t)) Y) ∧
    (∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      ∀ Y ∈ Ico (0:ℝ) y₀,
        |deriv (fun t => Real.log (markedF P g p (XR t)/markedModel g p t)) Y| ≤
          C/((complexity g p:ℝ)*A Y*r Y)) := by
  refine ⟨prefactor_primitive_identity,?_⟩
  intro p
  obtain ⟨Gne,hGne,hne⟩ := markedF_nonzero_eventually_all_markings P p
  obtain ⟨C,hC,G,hG,hbound⟩ := FoundationsTransportProof.marked_log_transport_all_markings_proved P p
  refine ⟨C,hC,max Gne G,by omega,?_⟩
  intro g hg Y hY
  have hs : Stable g p := by unfold Stable;omega
  have hAr := mul_pos (Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩) (r_pos Y hY)
  rw [markedF_model_log_deriv_exact_all_markings P g p hs Y hY (hne g (by omega) Y hY),
    abs_div,abs_of_pos hAr]
  calc _ ≤ (C/(complexity g p:ℝ))/(A Y*r Y) :=
          div_le_div_of_nonneg_right (hbound g (by omega) Y hY) hAr.le
       _ = _ := by ring

end WP.V5.FoundationsPrefactorProof
