import Papers.WP.Proof.Analysis.Painleve.CCH.LogEntranceGreenEstimate

/-! Ordinary bounded horizontal values exclude poles of the very same
canonical meromorphic PI function. Exact reverse error jets use its actual
ODE; no separate arbitrary ODE solution is identified by fiat. -/
noncomputable section
namespace WP.Analysis.PainleveLogEntrance
open Set Filter Complex Metric
open WP.External.PainleveAnalytic
open PainleveBorel PainleveNativeActual PainleveActualEntry PainleveActualTwoSector
open scoped Topology

lemma meromorphicNF_analytic_of_horizontal_bounded (f : ℂ → ℂ) (p : ℂ)
    (hf : MeromorphicNFAt f p) (B : ℝ)
    (hb : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ‖f ((ε : ℂ) + p)‖ ≤ B) :
    AnalyticAt ℂ f p := by
  rcases meromorphicNFAt_iff_analyticAt_or.mp hf with ha | ⟨_, hneg, _⟩
  · exact ha
  · have hi := tendsto_norm_cobounded_atTop.comp
      ((tendsto_cobounded_of_meromorphicOrderAt_neg hneg).comp
        (positive_horizontal_tendsto_punctured p))
    obtain ⟨ε, hε⟩ := ((hi.eventually_gt_atTop B).and hb).exists
    exact (not_lt_of_ge hε.2 hε.1).elim

/-- Bounded actual native values on a punctured horizontal approach imply
true regularity, rather than an equality involving a totalized pole value. -/
theorem actual_upper_analytic_of_horizontal_bounded (p : ℂ)
    (hp : p / (PainleveNativeActual.action : ℂ) ∈ slitPlane) (B : ℝ)
    (hb : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ‖actualNativeSolution .upper ((ε : ℂ) + p)‖ ≤ B) :
    AnalyticAt ℂ (actualNativeSolution .upper) p := by
  let f : ℂ → ℂ := fun x => actualNativePI .upper (coordinate x)
  let A : ℂ → ℂ := fun x => fifthRoot x ^ 2
  let b : ℂ → ℂ := fun x => 1 - 4 / (25 * x ^ 2)
  have hp0 := slit_input_ne_zero hp
  have hf : MeromorphicNFAt f p :=
    (meromorphicNFAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt p hp)
      (coordinate_deriv_ne_zero p hp0 hp)).mpr
        (actualNativePI_meromorphic .upper (mem_univ _))
  have ha : ContinuousAt A p := ((fifthRoot_analyticAt p hp).pow 2).continuousAt
  have hba : AnalyticAt ℂ b p := analyticAt_const.sub
    (analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp0)))
  have hu := (positive_horizontal_tendsto_punctured p).mono_right nhdsWithin_le_nhds
  have hA := (ha.tendsto.comp hu).norm.eventually_lt_const (lt_add_one ‖A p‖)
  have hB := (hba.continuousAt.tendsto.comp hu).norm.eventually_lt_const (lt_add_one ‖b p‖)
  have hfb : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ‖f ((ε : ℂ) + p)‖ ≤ (|B| + (‖b p‖ + 1)) * (‖A p‖ + 1) := by
    filter_upwards [hb, hA, hB] with ε hh hqa hqb
    have he0 := nativeTransform_reconstruct (actualNativePI .upper) ((ε : ℂ) + p)
    have he : (actualNativeSolution .upper ((ε : ℂ) + p) + b ((ε : ℂ) + p)) *
        A ((ε : ℂ) + p) = f ((ε : ℂ) + p) := by
      dsimp only [b, A, f]
      change (actualNativeSolution .upper ((ε : ℂ) + p) + 1 -
        4 / (25 * ((ε : ℂ) + p) ^ 2)) * fifthRoot ((ε : ℂ) + p) ^ 2 = _ at he0
      linear_combination he0
    rw [← he, norm_mul]
    have hsum := norm_add_le (actualNativeSolution .upper ((ε : ℂ) + p)) (b ((ε : ℂ) + p))
    apply mul_le_mul (hsum.trans (add_le_add (hh.trans (le_abs_self B)) hqb.le))
      hqa.le (norm_nonneg _) (by positivity)
  have hfa := meromorphicNF_analytic_of_horizontal_bounded f p hf _ hfb
  have hpi : AnalyticAt ℂ (actualNativePI .upper) (coordinate p) :=
    (analyticAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt p hp)
      (coordinate_deriv_ne_zero p hp0 hp)).mp hfa
  exact nativeTransform_analyticAt (actualNativePI .upper) p hp0 hp hpi

def actualReverseErrorJet (z₀ : ℂ) (s : ℝ) : Fin 2 → ℂ :=
  ![actualEntranceError (z₀ - (s : ℂ)), deriv actualEntranceError (z₀ - (s : ℂ))]

/-- The actual native/profile difference yields the exact first-order
reverse-horizontal system at every ordinary regular point. -/
theorem actualReverseErrorJet_hasDerivAt (z₀ : ℂ) (s : ℝ)
    (hz : (z₀ - (s : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (hs : z₀ - (s : ℂ) ∈ slitPlane) (hξ : entrancePhase (z₀ - (s : ℂ)) ≠ 12)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (s : ℂ))) :
    HasDerivAt (actualReverseErrorJet z₀)
      (reverseErrorRHS (z₀ - (s : ℂ)) (entranceModel (z₀ - (s : ℂ)))
        (nativeResidual entranceModel (z₀ - (s : ℂ))) (actualReverseErrorJet z₀ s)) s := by
  have he : AnalyticAt ℂ actualEntranceError (z₀ - (s : ℂ)) :=
    ha.sub (entranceModel_analyticAt hs hξ)
  have hp := (hasDerivAt_const (s : ℂ) z₀).sub (hasDerivAt_id (s : ℂ))
  have h0 := (he.differentiableAt.hasDerivAt.comp (s : ℂ) hp).comp_ofReal
  have h1 := (he.deriv.differentiableAt.hasDerivAt.comp (s : ℂ) hp).comp_ofReal
  have ho := actualEntranceError_equation hz hs hξ ha
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert h0 using 1 <;> simp [actualReverseErrorJet, reverseErrorRHS]
  · change HasDerivAt (fun r : ℝ => deriv actualEntranceError (z₀ - (r : ℂ)))
      (deriv actualEntranceError (z₀ - (s : ℂ)) / (z₀ - (s : ℂ)) -
        (1 + entranceModel (z₀ - (s : ℂ))) * actualEntranceError (z₀ - (s : ℂ)) -
          actualEntranceError (z₀ - (s : ℂ)) ^ 2 / 2 +
            nativeResidual entranceModel (z₀ - (s : ℂ))) s
    convert h1 using 1
    · rfl
    · linear_combination ho

lemma entranceBarrier_le_global {C ρ K L u s : ℝ}
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hsu : s ≤ u) (hsL : s ≤ L) :
    entranceBarrier C ρ K u s ≤ (C / ρ) * Real.exp ((7 / 4 : ℝ) * L + K) := by
  unfold entranceBarrier
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hρ.le)
  apply Real.exp_le_exp.mpr
  have he : Real.exp (s - u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

/-- A same-actual-PI finite-segment continuation theorem. Its inputs are
ordinary initial data and explicit bounds of the prescribed profile/residual.
It does not assume actual regularity or tracking on the segment. -/
theorem actual_upper_horizontal_control
    (z₀ : ℂ) {C ρ K R L : ℝ}
    (_hL : 0 ≤ L) (hρ : 16 ≤ ρ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hC : 16 * R < C) (hCp : 0 < C)
    (hc : ∀ s ∈ Icc (0 : ℝ) L,
      (z₀ - (s : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane ∧
        z₀ - (s : ℂ) ∈ slitPlane ∧ entrancePhase (z₀ - (s : ℂ)) ≠ 12)
    (hz : ∀ s ∈ Icc (0 : ℝ) L, ρ / 2 ≤ ‖z₀ - (s : ℂ)‖)
    (hm : ∀ s ∈ Icc (0 : ℝ) L,
      ‖entranceModel (z₀ - (s : ℂ))‖ ≤ K * Real.exp (s - L))
    (hr : ∀ s ∈ Icc (0 : ℝ) L,
      ‖nativeResidual entranceModel (z₀ - (s : ℂ))‖ ≤ R / ρ)
    (ha₀ : AnalyticAt ℂ (actualNativeSolution .upper) z₀)
    (hi : ‖actualReverseErrorJet z₀ 0‖ ≤ C / ρ)
    (hsmall : (C / ρ) * Real.exp ((7 / 4 : ℝ) * L + K) < 1) :
    ∀ s ∈ Icc (0 : ℝ) L,
      AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (s : ℂ)) ∧
        ‖actualReverseErrorJet z₀ s‖ ≤
          (C / ρ) * Real.exp ((7 / 4 : ℝ) * L + K) := by
  have hρp : 0 < ρ := by linarith
  let M := (C / ρ) * Real.exp ((7 / 4 : ℝ) * L + K)
  have hprefix (u : ℝ) (hu : u ∈ Icc (0 : ℝ) L)
      (hreg : ∀ s ∈ Icc (0 : ℝ) u,
        AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (s : ℂ))) :
      ‖actualReverseErrorJet z₀ u‖ ≤ M := by
    have subI : Icc (0 : ℝ) u ⊆ Icc (0 : ℝ) L := Icc_subset_Icc le_rfl hu.2
    have hy : ContinuousOn (actualReverseErrorJet z₀) (Icc (0 : ℝ) u) := by
      intro s hs
      exact (actualReverseErrorJet_hasDerivAt z₀ s (hc s (subI hs)).1
        (hc s (subI hs)).2.1 (hc s (subI hs)).2.2
        (hreg s hs)).continuousAt.continuousWithinAt
    have hd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) u) :=
      (actualReverseErrorJet_hasDerivAt z₀ s (hc s (subI ⟨hs.1, hs.2.le⟩)).1
        (hc s (subI ⟨hs.1, hs.2.le⟩)).2.1
        (hc s (subI ⟨hs.1, hs.2.le⟩)).2.2 (hreg s ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt (s := Ici s)
    have hmu (s : ℝ) (hs : s ∈ Ico (0 : ℝ) u) :
        ‖entranceModel (z₀ - (s : ℂ))‖ ≤ K * Real.exp (s - u) := by
      apply (hm s (subI ⟨hs.1, hs.2.le⟩)).trans
      apply mul_le_mul_of_nonneg_left _ hK
      exact Real.exp_le_exp.mpr (by linarith [hu.2])
    have hb := reverse_error_barrier
      (fun s => z₀ - (s : ℂ)) (fun s => entranceModel (z₀ - (s : ℂ)))
      (fun s => nativeResidual entranceModel (z₀ - (s : ℂ)))
      (actualReverseErrorJet z₀) hρ hK hR hC hCp hy hd
      (fun s hs => hz s (subI ⟨hs.1, hs.2.le⟩)) hmu
      (fun s hs => hr s (subI ⟨hs.1, hs.2.le⟩)) hi
      (fun s hs => (entranceBarrier_le_global hCp.le hρp hK hs.2 (hs.2.trans hu.2)).trans hsmall.le)
    exact (hb u ⟨hu.1, le_rfl⟩).trans
      (entranceBarrier_le_global hCp.le hρp hK le_rfl hu.2)
  let good : Set ℝ := {s | AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (s : ℂ))}
  have hg : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    exact (show ContinuousAt (fun s : ℝ => z₀ - (s : ℂ)) s by fun_prop).tendsto.eventually
      hs.eventually_analyticAt
  have hall : ∀ s ∈ Icc (0 : ℝ) L, s ∈ good := by
    by_contra hn
    have hne : (Icc (0 : ℝ) L \ good).Nonempty := by
      push Not at hn
      obtain ⟨s, hs, hbad⟩ := hn
      exact ⟨s, hs, hbad⟩
    obtain ⟨a, ha⟩ := (isCompact_Icc.diff hg).exists_isLeast hne
    have hai : a ∈ Icc (0 : ℝ) L := ha.1.1
    have habad := ha.1.2
    have ha0 : 0 < a := by
      have hne0 : a ≠ 0 := by
        intro he
        apply habad
        simpa only [good, Set.mem_ofPred_eq, he, Complex.ofReal_zero, sub_zero] using ha₀
      exact lt_of_le_of_ne hai.1 (Ne.symm hne0)
    have hprior (s : ℝ) (hs : s ∈ Icc (0 : ℝ) L) (hsa : s < a) : s ∈ good := by
      by_contra hbad
      have hsBad : s ∈ Icc (0 : ℝ) L \ good := ⟨hs, hbad⟩
      have := ha.2 hsBad
      linarith
    have hbounded : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ‖actualNativeSolution .upper ((ε : ℂ) + (z₀ - (a : ℂ)))‖ ≤ K + M := by
      filter_upwards [Ioo_mem_nhdsGT ha0] with ε hε
      let s := a - ε
      have hs : s ∈ Icc (0 : ℝ) L := ⟨by dsimp [s]; linarith [hε.2],
        by dsimp [s]; linarith [hai.2, hε.1]⟩
      have hsa : s < a := by dsimp [s]; linarith [hε.1]
      have hreg : ∀ v ∈ Icc (0 : ℝ) s,
          AnalyticAt ℂ (actualNativeSolution .upper) (z₀ - (v : ℂ)) := by
        intro v hv
        exact hprior v ⟨hv.1, hv.2.trans hs.2⟩ (hv.2.trans_lt hsa)
      have hb := hprefix s hs hreg
      have he : ‖actualEntranceError (z₀ - (s : ℂ))‖ ≤ M :=
        (norm_le_pi_norm (actualReverseErrorJet z₀ s) 0).trans hb
      have hm' : ‖entranceModel (z₀ - (s : ℂ))‖ ≤ K := by
        apply (hm s hs).trans
        have hh : Real.exp (s - L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
        nlinarith
      have hval : actualNativeSolution .upper (z₀ - (s : ℂ)) =
          entranceModel (z₀ - (s : ℂ)) + actualEntranceError (z₀ - (s : ℂ)) := by
        unfold actualEntranceError
        ring
      rw [show (ε : ℂ) + (z₀ - (a : ℂ)) = z₀ - (s : ℂ) by dsimp [s]; push_cast; ring]
      rw [hval]
      exact (norm_add_le _ _).trans (add_le_add hm' he)
    have hregular := actual_upper_analytic_of_horizontal_bounded
      (z₀ - (a : ℂ)) (hc a hai).1 (K + M) hbounded
    exact habad hregular
  intro s hs
  exact ⟨hall s hs, hprefix s hs (fun v hv => hall v ⟨hv.1, hv.2.trans hs.2⟩)⟩

end WP.Analysis.PainleveLogEntrance
