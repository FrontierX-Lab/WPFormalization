import Papers.WP.Proof.Spectral.Huang.Mean.SmoothTraceExpectation
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.Coordinate

/-! Uniform compression control for tests whose support can touch the edge. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Polynomial
open scoped Topology
universe u v w

namespace WP.V5.Spectral.CriticalMeanProof

open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource CriticalCountProof DetectorProof
open MultiplierWindow

private theorem exists_exceptional_band_test (u v : ℝ) (hu : 1 < u) (huv : u ≤ v) :
    ∃ ξ : ℝ → ℝ, ExceptionalTest ξ ∧ (∀ x, ξ x ∈ Icc 0 1) ∧
      ∀ x ∈ Icc u v, ξ x=1 := by
  let m := (u+v)/2
  let e := (u-1)/4
  have he : 0<e := by dsimp [e]; linarith
  let f : ContDiffBump m :=
    ⟨(v-u)/2+e,(v-u)/2+2*e,by linarith,by linarith⟩
  refine ⟨f,⟨f.contDiff, f.hasCompactSupport,?_⟩,fun x => ⟨f.nonneg,f.le_one⟩,?_⟩
  · intro x hx
    rw [f.tsupport_eq] at hx
    have h := (abs_le.mp
      (by simpa only [Metric.mem_closedBall, Real.dist_eq] using hx : |x - m| ≤ f.rOut)).1
    change 1<x
    dsimp [f,m,e] at h
    linarith
  · intro x hx
    apply f.one_of_mem_closedBall
    simp only [Metric.mem_closedBall,Real.dist_eq]
    apply abs_le.mpr
    dsimp [f,m]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)

/-- The full nonnegative compressed spectral weight below one quarter is
summable and controlled by the original positive trace. This conclusion
also applies if the list approaches the threshold. -/
theorem smooth_compressed_exceptional_weights
    (b : HuangBump) (d : HuangPolynomialData G H A b) (g n Q : ℕ)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (X : G.Moduli g n (fun _ => 0)) :
    let hs : WP.Stable g n := by unfold WP.Stable; omega
    let w (j : ℕ) := exceptionalTerm S b X id j*retainedMass A B W S R g n hs X d.length Q j
    let v (j : ℕ) := exceptionalMultiplier b ((S.positiveEigenvalue X j).getD (1/4))
    let F := actualTrace A B W g n hs X b Q 1 d.length
    (∀ j, 0≤w j) ∧ Summable w ∧ (∑' j, w j)≤F ∧
      (∀ j, 0<w j → v j ∈ Ioc 1 (huangMultiplierA b)) ∧
      ∀ ξ : ℝ → ℝ, smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*ξ x) =
        ∑' j, w j*ξ (v j) := by
  classical
  dsimp only
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let w (j : ℕ) := exceptionalTerm S b X id j*retainedMass A B W S R g n hs X d.length Q j
  let v (j : ℕ) := exceptionalMultiplier b ((S.positiveEigenvalue X j).getD (1/4))
  let F := actualTrace A B W g n hs X b Q 1 d.length
  have hwB : ∀ j, 0≤w j := by
    intro j
    apply mul_nonneg _ (integral_nonneg (fun _ => Complex.normSq_nonneg _))
    unfold exceptionalTerm
    cases h : S.positiveEigenvalue X j with
    | none => exact le_rfl
    | some ell =>
      by_cases hell : 0<ell ∧ ell<1/4
      · simpa only [ite_eq_left hell,id_eq] using (multiplier_range b ell hell.1).1
      · simp only [ite_eq_right hell,le_refl]
  have hv (j : ℕ) (hj : 0<w j) : v j ∈ Ioc 1 (huangMultiplierA b) := by
    cases h : S.positiveEigenvalue X j with
    | none => simp [w,exceptionalTerm,h] at hj
    | some ell =>
      by_cases hell : 0<ell ∧ ell<1/4
      · simp only [v,h,Option.getD_some]
        refine ⟨?_,(multiplier_range b ell hell.1).2⟩
        have hA : ell ∈ Iic (1/4:ℝ) := hell.2.le
        have hB : (1/4:ℝ) ∈ Iic (1/4:ℝ) := mem_Iic.mpr le_rfl
        have hS := (PhysicalEnergy.multiplier_strictAntiOn b) hA hB hell.2
        simpa only [multiplier_at_edge] using hS
      · simp only [w,exceptionalTerm,h,ite_eq_right hell,zero_mul,lt_self_iff_false] at hj
  have hTerm (φ : ℝ → ℝ) (j : ℕ) :
      exceptionalTerm S b X (fun x => x*φ x) j*retainedMass A B W S R g n hs X d.length Q j =
        w j*φ (v j) := by
    cases h : S.positiveEigenvalue X j with
    | none => simp [w,exceptionalTerm,h]
    | some ell =>
      by_cases hell : 0<ell ∧ ell<1/4
      · simp only [w,v,exceptionalTerm,h,ite_eq_left hell,id_eq,Option.getD_some]
        ring
      · simp only [w,exceptionalTerm,h,ite_eq_right hell,zero_mul]
  have hEval (φ : ℝ → ℝ) :
      smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*φ x) =
        ∑' j, w j*φ (v j) := tsum_congr (hTerm φ)
  have hZero : ExceptionalTest (fun _ => 0) := by
    refine ⟨contDiff_const,by simp [HasCompactSupport],?_⟩
    simp
  have hClass := smooth_compression_domination G H A B W S R b d (fun _ => 0) hZero g n Q hg hn hQ X
  have hTrace₀ : actualRemovedTrace A B W g n hs X b Q 0 d.length = 0 := by
    have h := hClass.2 0 0 le_rfl (by simp)
    have hz : smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*0) = 0 := by
      rw [hEval]
      simp
    simpa only [hz,zero_sub,abs_neg,zero_mul,abs_nonpos_iff] using h
  have hFinite (s : Finset ℕ) : ∃ l : ℝ, 1<l ∧ l≤huangMultiplierA b ∧
      ∀ j∈s, 0<w j → l≤v j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨huangMultiplierA b,bump_multiplier_gt_one b,le_rfl,by simp⟩
    | insert i s hnot ih =>
      obtain ⟨l,hl,hlA,hold⟩ := ih
      by_cases h : 0<w i
      · have hi := hv i h
        refine ⟨min l (v i),lt_min hl hi.1,(min_le_left _ _).trans hlA,?_⟩
        intro j hj hjW
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hold j hj hjW)
      · refine ⟨l,hl,hlA,?_⟩
        intro j hj hjW
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (h hjW).elim
        · exact hold j hj hjW
  have hSum (s : Finset ℕ) : ∑ j ∈ s,w j ≤ F := by
    obtain ⟨l,hl,hlA,hlow⟩ := hFinite s
    obtain ⟨φ,hφ,hRange,hOne⟩ := exists_exceptional_band_test l (huangMultiplierA b) hl hlA
    obtain ⟨ε,_,hε,_,_,_,hWindow⟩ := multiplier_test_window b φ hφ
    have hSl : Summable (fun j => w j*φ (v j)) := by
      have hF : Summable (fun j => exceptionalTerm S b X (fun x=>x*φ x) j*
          retainedMass A B W S R g n hs X d.length Q j) := by
        apply summable_of_ne_finset_zero
          (s := (R.finite_below g n X (1/4-ε) (by linarith)).toFinset)
        intro j hj
        rw [exceptionalTerm_zero_outside S b X (fun x=>x*φ x) (1/4-ε)
          (fun ell hp hq h => (hWindow ell hp hq).2 h) j
          (by simpa only [Set.Finite.mem_toFinset] using hj), zero_mul]
      exact hF.congr (hTerm φ)
    have hEq : ∑ j∈s,w j = ∑ j∈s,w j*φ (v j) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hw : 0<w j
      · rw [hOne _ ⟨hlow j hj hw,(hv j hw).2⟩,mul_one]
      · rw [le_antisymm (not_lt.mp hw) (hwB j),zero_mul]
    have hCompression := (smooth_compression_domination G H A B W S R b d φ hφ g n Q hg hn hQ X).2
      0 1 zero_le_one (by intro x hx; simpa [abs_of_nonneg (hRange x).1] using (hRange x).2)
    rw [hTrace₀,sub_zero,one_mul] at hCompression
    rw [hEq]
    exact (hSl.sum_le_tsum s (fun j _ => mul_nonneg (hwB j) (hRange _).1)).trans
      (le_abs_self _ |>.trans (by simpa only [hEval] using hCompression))
  exact ⟨hwB,summable_of_sum_le hwB hSum,Real.tsum_le_of_sum_le hwB hSum,hv,hEval⟩

/-- Continuous tests on the closed multiplier interval induce a
Lipschitz trace readout controlled by the same positive trace. -/
theorem smooth_compressed_trace_difference
    (b : HuangBump) (d : HuangPolynomialData G H A b) (g n Q : ℕ)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (X : G.Moduli g n (fun _ => 0))
    (ξ χ : ℝ → ℝ) (hξ : ContinuousOn ξ (Icc 0 (huangMultiplierA b)))
    (hχ : ContinuousOn χ (Icc 0 (huangMultiplierA b))) (δ : ℝ) (hδ : 0 ≤ δ)
    (hDiff : ∀ x ∈ Icc 0 (huangMultiplierA b), |ξ x - χ x| ≤ δ) :
    let hs : WP.Stable g n := by unfold WP.Stable; omega
    |smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*ξ x)-
      smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*χ x)|≤
      δ*actualTrace A B W g n hs X b Q 1 d.length := by
  dsimp only
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let w (j : ℕ) := exceptionalTerm S b X id j*retainedMass A B W S R g n hs X d.length Q j
  let v (j : ℕ) := exceptionalMultiplier b ((S.positiveEigenvalue X j).getD (1/4))
  let F := actualTrace A B W g n hs X b Q 1 d.length
  obtain ⟨hw,hwS,hMass,hv,hEval⟩ := smooth_compressed_exceptional_weights G H A B W S R b d
    g n Q hg hn hQ X
  have hw' (j : ℕ) : 0≤w j := hw j
  have hv' (j : ℕ) (hj : 0<w j) : v j ∈ Icc 0 (huangMultiplierA b) :=
    ⟨zero_le_one.trans (hv j hj).1.le,(hv j hj).2⟩
  have bound_series (u : ℝ → ℝ) (M : ℝ) (hM : 0≤M)
      (hU : ∀ x∈Icc 0 (huangMultiplierA b), |u x|≤M) :
      Summable (fun j => ‖w j*u (v j)‖) ∧ (∑' j, ‖w j*u (v j)‖) ≤ M*F := by
    have hs (s : Finset ℕ) : ∑ j∈s, ‖w j*u (v j)‖ ≤ M*F := by
      calc
        _ ≤ ∑ j∈s,M*w j := by
          apply Finset.sum_le_sum
          intro j _
          by_cases h : 0<w j
          · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw' j),mul_comm M]
            exact mul_le_mul_of_nonneg_left (hU _ (hv' j h)) (hw' j)
          · rw [le_antisymm (not_lt.mp h) (hw' j),zero_mul,mul_zero,norm_zero]
        _ = M*(∑ j∈s,w j) := (Finset.mul_sum _ _ _).symm
        _ ≤ M*(∑' j,w j) := mul_le_mul_of_nonneg_left (hwS.sum_le_tsum s (fun j _ => hw' j)) hM
        _ ≤ M*F := mul_le_mul_of_nonneg_left hMass hM
    exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hs,
      Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hs⟩
  have hSummable (u : ℝ → ℝ) (hU : ContinuousOn u (Icc 0 (huangMultiplierA b))) :
      Summable (fun j => w j*u (v j)) := by
    obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hU.abs).bddAbove
    have hbound (x : ℝ) (hx : x∈Icc 0 (huangMultiplierA b)) : |u x| ≤ max M 0 :=
      (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    exact (bound_series u (max M 0) (le_max_right _ _) hbound).1.of_norm
  have hS₁ := hSummable ξ hξ
  have hS₂ := hSummable χ hχ
  obtain ⟨hS,hB⟩ := bound_series (fun x => ξ x-χ x) δ hδ hDiff
  rw [hEval ξ,hEval χ,←hS₁.tsum_sub hS₂]
  simp_rw [←mul_sub]
  exact (by simpa only [Real.norm_eq_abs] using
    (norm_tsum_le_tsum_norm hS).trans hB : _)

/-- Compact smooth tests that are flat at one are uniform limits of
admissible shifted tests with support bounded away from one. -/
private theorem flat_exceptional_test_sequence (ξ : ℝ → ℝ)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hCompact : HasCompactSupport ξ)
    (hZero : ∀ x ≤ 1, ξ x = 0) :
    ∃ η : ℕ → ℝ → ℝ, (∀ k, ExceptionalTest (η k)) ∧
      ∀ δ>0, ∀ᶠ k in atTop, ∀ x, |η k x-ξ x|≤δ := by
  let r (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  let η (k : ℕ) (x : ℝ) := ξ (x-r k)
  have hr (k : ℕ) : 0<r k := by dsimp [r]; positivity
  have hLimit : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨η,?_,?_⟩
  · intro k
    have hC : HasCompactSupport (η k) := by
      rw [show η k = ξ ∘ (Homeomorph.addRight (-r k) : ℝ → ℝ) by
        funext x
        simp only [η,Function.comp_apply,Homeomorph.coe_addRight,sub_eq_add_neg]]
      exact hCompact.comp_homeomorph _
    have hS : Function.support (η k) ⊆ Ici (1+r k) := by
      intro x hx
      by_contra h
      change ¬ (1+r k≤x) at h
      exact hx (hZero _ (by have := not_le.mp h; linarith))
    exact ⟨hξ.comp (contDiff_id.sub contDiff_const),hC,
      (closure_minimal hS isClosed_Ici).trans (fun x hx => by
        have hh : 1+r k≤x := hx
        change 1<x
        linarith [hr k])⟩
  · intro δ hδ
    have hU := hCompact.uniformContinuous_of_continuous hξ.continuous
    obtain ⟨ε,hε,hThreshold⟩ := Metric.uniformContinuous_iff.mp hU δ hδ
    filter_upwards [hLimit.eventually_lt_const hε] with k hk x
    have hDistance : dist (x-r k) x = r k := by
      rw [Real.dist_eq,show x-r k-x= -r k by ring,abs_neg,abs_of_pos (hr k)]
    have h := hThreshold (a:=x-r k) (b:=x) (hDistance.trans_lt hk)
    exact (by simpa only [η,Real.dist_eq] using h.le : |η k x-ξ x|≤δ)

/-- Compression measurability and its polynomial approximation bound extend
to the original flat tests at the quarter edge by the actual trace norm. -/
theorem smooth_compression_to_edge
    (b : HuangBump) (d : HuangPolynomialData G H A b) (g n Q : ℕ)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (ξ : ℝ → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hCompact : HasCompactSupport ξ) (hZero : ∀ x ≤ 1, ξ x = 0) :
    let hs : WP.Stable g n := by unfold WP.Stable; omega
    Measurable (fun X : G.Moduli g n (fun _=>0) =>
      smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*ξ x)) ∧
    ∀ (X : G.Moduli g n (fun _=>0)) (p : Polynomial ℝ) (δ : ℝ), 0≤δ →
      (∀ x∈Icc 0 (huangMultiplierA b), |p.eval x-ξ x|≤δ) →
      |smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x=>x*ξ x)-
        actualRemovedTrace A B W g n hs X b Q p d.length| ≤
        δ*actualTrace A B W g n hs X b Q 1 d.length := by
  dsimp only
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  obtain ⟨η,hη,hShift⟩ := flat_exceptional_test_sequence ξ hξ hCompact hZero
  let E (ξ : ℝ → ℝ) (X : G.Moduli g n (fun _=>0)) :=
    smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*ξ x)
  let F (X : G.Moduli g n (fun _=>0)) := actualTrace A B W g n hs X b Q 1 d.length
  have hF (X : G.Moduli g n (fun _=>0)) : 0≤F X :=
    (smooth_compression_domination G H A B W S R b d (η 0) (hη 0) g n Q hg hn hQ X).1
  have hLim (X : G.Moduli g n (fun _=>0)) :
      Tendsto (fun k => E (η k) X) atTop (𝓝 (E ξ X)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let t := ε/(F X+1)
    have hF₁ : 0<F X+1 := by linarith [hF X]
    have ht : 0<t := div_pos hε hF₁
    filter_upwards [hShift t ht] with k hk
    have hD := smooth_compressed_trace_difference G H A B W S R b d g n Q hg hn hQ X (η k) ξ
      (hη k).1.continuous.continuousOn hξ.continuous.continuousOn t ht.le (fun x _ => hk x)
    change |E (η k) X-E ξ X|≤t*F X at hD
    have hLt : t*F X<ε := by
      dsimp [t]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hF₁).mpr (by nlinarith only [hε])
    rw [Real.dist_eq]
    exact hD.trans_lt hLt
  refine ⟨measurable_of_tendsto_metrizable (f := fun k => E (η k))
    (fun k => (smooth_trace_measurable G H A B W S R b (η k) (hη k) g n hg hn
      d.length d.length_ge_one Q hQ).2) (tendsto_pi_nhds.2 hLim),?_⟩
  intro X p δ hδ hApprox
  let P := actualRemovedTrace A B W g n hs X b Q p d.length
  change |E ξ X-P|≤δ*F X
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := ε/(2*(F X+1))
  have hDen : 0<2*(F X+1) := by linarith [hF X]
  have ht : 0<t := div_pos hε hDen
  obtain ⟨k,hK⟩ := (hShift t ht).exists
  have hDif := smooth_compressed_trace_difference G H A B W S R b d g n Q hg hn hQ X (η k) ξ
    (hη k).1.continuous.continuousOn hξ.continuous.continuousOn t ht.le (fun x _ => hK x)
  change |E (η k) X-E ξ X|≤t*F X at hDif
  have hPoly (x : ℝ) (hx : x∈Icc 0 (huangMultiplierA b)) : |p.eval x-η k x|≤δ+t := by
    have h := abs_sub_le (p.eval x) (ξ x) (η k x)
    have h' : |ξ x-η k x|≤t := by rw [abs_sub_comm]; exact hK x
    exact h.trans (add_le_add (hApprox x hx) h')
  have h := (smooth_compression_domination G H A B W S R b d (η k) (hη k)
    g n Q hg hn hQ X).2 p (δ+t) (add_nonneg hδ ht.le) hPoly
  change |E (η k) X-P|≤(δ+t)*F X at h
  have hSmall : 2*(t*F X)≤ε := by
    dsimp [t]
    rw [div_mul_eq_mul_div,←mul_div_assoc]
    exact (div_le_iff₀ hDen).mpr (by nlinarith only [hε])
  calc
    _ ≤ |E ξ X-E (η k) X|+|E (η k) X-P| := abs_sub_le _ _ _
    _ ≤ t*F X+(δ+t)*F X := add_le_add (by rwa [abs_sub_comm]) h
    _ ≤ δ*F X+ε := by linarith only [hSmall]

/-- The compression only reads the original closed multiplier interval.
A compact representative supplies measurability without a support
condition on the given smooth test. -/
theorem smooth_compression_on_interval_flat
    (b : HuangBump) (d : HuangPolynomialData G H A b) (g n Q : ℕ)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (ξ : ℝ → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hZero : ∀ x ∈ Icc 0 (1 : ℝ), ξ x = 0) :
    let hs : WP.Stable g n := by unfold WP.Stable; omega
    Measurable (fun X : G.Moduli g n (fun _=>0) =>
      smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*ξ x)) ∧
    ∀ (X : G.Moduli g n (fun _=>0)) (p : Polynomial ℝ) (δ : ℝ), 0≤δ →
      (∀ x∈Icc 0 (huangMultiplierA b), |p.eval x-ξ x|≤δ) →
      |smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x=>x*ξ x)-
        actualRemovedTrace A B W g n hs X b Q p d.length| ≤
        δ*actualTrace A B W g n hs X b Q 1 d.length := by
  classical
  dsimp only
  let a := huangMultiplierA b
  have ha : 0<a := zero_lt_one.trans (bump_multiplier_gt_one b)
  let f : ContDiffBump (0:ℝ) := ⟨a+1,a+2,by linarith,by linarith⟩
  let u (x : ℝ) := if x≤1 then 0 else ξ x
  let η (x : ℝ) := f x*u x
  have hu : ContDiff ℝ (⊤:ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0<x
    · have h : u =ᶠ[𝓝 x] ξ := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        unfold u
        split_ifs with h
        · exact (hZero y ⟨hy.le,h⟩).symm
        · rfl
      exact hξ.contDiffAt.congr_of_eventuallyEq h
    · have h : u =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
        filter_upwards [Iio_mem_nhds ((not_lt.mp hx).trans_lt zero_lt_one)] with y hy
        exact ite_eq_left hy.le
      exact contDiffAt_const.congr_of_eventuallyEq h
  have hη : ContDiff ℝ (⊤:ℕ∞) η := f.contDiff.mul hu
  have hC : HasCompactSupport η := f.hasCompactSupport.mul_right
  have hZ (x : ℝ) (hx : x≤1) : η x=0 := by simp [η,u,hx]
  have he (x : ℝ) (hx : x∈Icc 0 a) : η x=ξ x := by
    have hf : f x=1 := by
      apply f.one_of_mem_closedBall
      simp only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx.1]
      dsimp only [f]
      linarith [hx.2]
    change f x * u x = ξ x
    rw [hf,one_mul]
    unfold u
    split_ifs with h
    · exact (hZero x ⟨hx.1,h⟩).symm
    · rfl
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  have hE (X : G.Moduli g n (fun _=>0)) :
      smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*η x) =
      smoothRemovedTrace A B W S R g n hs X b d.length Q (fun x => x*ξ x) := by
    obtain ⟨hw,_,_,hv,hEval⟩ := smooth_compressed_exceptional_weights G H A B W S R b d
      g n Q hg hn hQ X
    rw [hEval,hEval]
    apply tsum_congr
    intro j
    by_cases h : 0 < exceptionalTerm S b X id j * retainedMass A B W S R g n hs X d.length Q j
    · have hV := hv j h
      rw [he _ ⟨zero_le_one.trans hV.1.le,hV.2⟩]
    · have hW := le_antisymm (not_lt.mp h) (hw j)
      simp only [hW,zero_mul]
  obtain ⟨hM,hB⟩ := smooth_compression_to_edge G H A B W S R b d g n Q hg hn hQ η hη hC hZ
  refine ⟨?_,?_⟩
  · simpa only [hE] using hM
  · intro X p δ hδ hApprox
    have h' (x : ℝ) (hx : x∈Icc 0 a) : |p.eval x-η x|≤δ := by rw [he x hx]; exact hApprox x hx
    simpa only [hE] using hB X p δ hδ h'

end WP.V5.Spectral.CriticalMeanProof
