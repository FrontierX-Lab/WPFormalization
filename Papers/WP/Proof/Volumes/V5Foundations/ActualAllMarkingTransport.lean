import Papers.WP.Proof.Marked.ShiftedTransport
import Papers.WP.Proof.Volumes.StringFlowProof
/-! Exact source PF8 for every marking count, including the stable unmarked
case. Refined cusp inversion itself supplies eventual denominator positivity. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTransportProof
open Set

lemma shifted_ne_of_W_pos (P : PsiTheory) (g p : ℕ) (Y : ℝ) (hY : Y ∈ Ico 0 y₀)
    (hw : 0 < W P g p Y) : shifted P g (List.replicate p 0) Y ≠ 0 := by
  intro hz
  apply hw.ne'
  simp only [W,normalized,ite_eq_right (ne_of_lt hY.2),hz,mul_zero]

lemma scaled_shifted_ratio_of_W_pos (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) (hw : 0 < W P g p Y) :
    A Y*r Y*(a Y*shifted P g (List.replicate (p+1) 0) Y/shifted P g (List.replicate p 0) Y)=
      A Y*(complexity g p:ℝ)/((complexity g p:ℝ)*W P g p Y/W P g (p+1) Y) := by
  have hs' : Stable g (p+1) := by unfold Stable at *;omega
  have hsp := shifted_ne_of_W_pos P g p Y hY hw
  have hsc := shifted_ne_of_W_pos P g (p+1) Y hY
    (W_pos P g (p+1) (by omega) hs' Y ⟨hY.1,hY.2.le⟩)
  have ha := (a_pos Y hY).ne'
  have hr := (r_pos Y hY).ne'
  have hh : (complexity g p:ℝ)≠0 := by
    exact_mod_cast (show complexity g p≠0 by unfold complexity Stable at *;omega)
  have h4 : (4:ℝ)^g≠0 := by positivity
  have hc : complexity g (p+1)=complexity g p+1 := by unfold complexity Stable at *;omega
  have hm : dimension g (p+1)=dimension g p+1 := by unfold dimension Stable at *;omega
  have hd (q : ℕ) : deficit g (List.replicate q 0)=dimension g q := by simp [deficit]
  unfold W normalized
  simp only [ite_eq_right (ne_of_lt hY.2),List.length_replicate,hd,hc,hm,pow_succ]
  field_simp

theorem marked_log_transport_all_markings_proved (P : PsiTheory) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Ico (0:ℝ) y₀,
      |A Y*r Y*deriv (fun t => Real.log (markedF P g p (XR t))) Y -
        ((complexity g p:ℝ)+transportBeta p Y)| ≤ C/(complexity g p:ℝ) := by
  obtain ⟨a,ha,hA⟩ := singleMarking_A_uniform_lower
  obtain ⟨B,hB,hboundA⟩ := dilaton_A_abs_uniform
  obtain ⟨K,hK,hboundK⟩ := dilaton_correction_abs_uniform p
  obtain ⟨c,hc,G,hcusp⟩ := refined_cusp_proof P p
  let D : ℝ := K/a
  have hD : 0<D := div_pos hK ha
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(K+c)/a+D+1)
  let C : ℝ := (2/a)*(B*D^2+2*c)
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨C,hC,2+G+N,by omega,?_⟩
  intro g hg Y hY
  have hYc : Y ∈ Set.Icc (0:ℝ) y₀ := ⟨hY.1,hY.2.le⟩
  have hstable : Stable g p := by unfold Stable;omega
  have hh : (1:ℝ) ≤ complexity g p := by exact_mod_cast (show 1 ≤ complexity g p by unfold complexity;omega)
  have hhp : (0:ℝ)<complexity g p := by linarith
  have hNg : (N:ℝ) ≤ complexity g p := by
    exact_mod_cast (show N ≤ complexity g p by unfold complexity;omega)
  have hlarge : 2*(K+c)/a+D+1<(complexity g p:ℝ) := hN.trans_le hNg
  have hβ : |dilatonBeta p Y| ≤ D := by
    apply (le_div_iff₀ ha).2
    have haY := hA Y hYc
    have hAY : 0<A Y := ha.trans_le haY
    have hi := hboundK Y hYc
    rw [abs_mul,abs_of_pos hAY] at hi
    calc _  ≤  |dilatonBeta p Y| * A Y := mul_le_mul_of_nonneg_left haY (abs_nonneg _)
         _  ≤  K := by nlinarith [hi]
  let h : ℝ := complexity g p
  let u : ℝ := h*W P g p Y/W P g (p+1) Y
  have he : |u-A Y*(1-dilatonBeta p Y/h)| ≤ c/h^2 := hcusp g (by omega) Y hYc
  have hDle : D ≤ h := by dsimp only [h];have := div_pos (show 0<2*(K+c) by positivity) ha;linarith
  have hsmall : (K+c)/h ≤ a/2 := by
    apply (div_le_iff₀ hhp).2
    have hi := (div_lt_iff₀ ha).mp (show 2*(K+c)/a<h by dsimp only [h];linarith)
    nlinarith
  have hcdiv : c/h^2 ≤ c/h := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hhp) hhp).2
    have hi : h ≤ h^2 := by dsimp only [h];nlinarith
    exact mul_le_mul_of_nonneg_left hi hc.le
  have hab : A Y*dilatonBeta p Y/h ≤ K/h := by
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hboundK Y hYc)) hhp.le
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
  have hFne : markedF P g p (XR Y) ≠ 0 := by
    rw [←string_flow_proof P g p hstable Y hY]
    exact shifted_ne_of_W_pos P g p Y hY hWp
  have hd := (markedF_parameter_hasDerivAt P g p Y hY).log hFne
  have hstable' : Stable g (p+1) := by unfold Stable;omega
  rw [hd.deriv,←string_flow_proof P g p hstable Y hY,
    ←string_flow_proof P g (p+1) hstable' Y hY,
    scaled_shifted_ratio_of_W_pos P g p hstable Y hY hWp]
  change |A Y*h/u-(h+dilatonBeta p Y)| ≤ C/h
  exact Analysis.second_order_ratio_inverse u (A Y) (dilatonBeta p Y) h c a B D hh ha hu hc.le
      (hboundA Y hYc) hβ hDle he

end WP.V5.FoundationsTransportProof
