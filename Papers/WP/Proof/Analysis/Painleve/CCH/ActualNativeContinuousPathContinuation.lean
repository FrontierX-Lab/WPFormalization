import Papers.WP.Proof.Analysis.Painleve.CCH.UniformScaledPrefixField
import Mathlib.Analysis.ODE.ExistUnique

/-! Bounded continuous-path approaches exclude genuine poles of the same
actual PI realization. Timed native uniqueness does not require X' nonzero. -/
noncomputable section
namespace WP.Analysis.PainlevePositivePrefix
open Complex Set Filter Metric
open PainleveBorel PainleveNativeActual PainleveNativeEnergy PainleveLogEntrance
open WP.External.PainleveAnalytic
open scoped Topology

lemma meromorphicNF_analytic_of_filter_bounded {α : Type*} {l : Filter α} [NeBot l]
    (f : ℂ → ℂ) (p : ℂ) (hf : MeromorphicNFAt f p) (φ : α → ℂ)
    (hφ : Tendsto φ l (𝓝[≠] p)) (B : ℝ) (hb : ∀ᶠ a in l, ‖f (φ a)‖ ≤ B) :
    AnalyticAt ℂ f p := by
  rcases meromorphicNFAt_iff_analyticAt_or.mp hf with ha | ⟨_, hneg, _⟩
  · exact ha
  · have hi := tendsto_norm_cobounded_atTop.comp
      ((tendsto_cobounded_of_meromorphicOrderAt_neg hneg).comp hφ)
    obtain ⟨a, ha⟩ := ((hi.eventually_gt_atTop B).and hb).exists
    exact (not_lt_of_ge ha.2 ha.1).elim

/-- True same-actual regularity from a punctured approach. No totalized value
at the candidate endpoint is used as boundedness information. -/
theorem actual_upper_analytic_of_filter_bounded {α : Type*} {l : Filter α} [NeBot l]
    (p : ℂ) (hp : p / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (φ : α → ℂ) (hφ : Tendsto φ l (𝓝[≠] p)) (B : ℝ)
    (hb : ∀ᶠ a in l, ‖actualNativeSolution .upper (φ a)‖ ≤ B) :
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
  have ht := hφ.mono_right nhdsWithin_le_nhds
  have hA := (ha.tendsto.comp ht).norm.eventually_lt_const (lt_add_one ‖A p‖)
  have hB := (hba.continuousAt.tendsto.comp ht).norm.eventually_lt_const (lt_add_one ‖b p‖)
  have hfb : ∀ᶠ a in l, ‖f (φ a)‖ ≤ (|B| + (‖b p‖ + 1)) * (‖A p‖ + 1) := by
    filter_upwards [hb, hA, hB] with a hh hqa hqb
    have he0 := nativeTransform_reconstruct (actualNativePI .upper) (φ a)
    have he : (actualNativeSolution .upper (φ a) + b (φ a)) * A (φ a) = f (φ a) := by
      dsimp only [b, A, f]
      change (actualNativeSolution .upper (φ a) + 1 -
        4 / (25 * φ a ^ 2)) * fifthRoot (φ a) ^ 2 = _ at he0
      linear_combination he0
    rw [← he, norm_mul]
    have hsum := norm_add_le (actualNativeSolution .upper (φ a)) (b (φ a))
    apply mul_le_mul (hsum.trans (add_le_add (hh.trans (le_abs_self B)) hqb.le))
      hqa.le (norm_nonneg _) (by positivity)
  have hfa := meromorphicNF_analytic_of_filter_bounded f p hf φ hφ _ hfb
  have hpi : AnalyticAt ℂ (actualNativePI .upper) (coordinate p) :=
    (analyticAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt p hp)
      (coordinate_deriv_ne_zero p hp0 hp)).mp hfa
  exact nativeTransform_analyticAt (actualNativePI .upper) p hp0 hp hpi

def prefixTimedNativeRHS (X D : ℝ → ℂ) (t : ℝ) (Y : PrefixState) : PrefixState :=
  ![D t * Y 1, D t * (Y 0 + Y 0 ^ 2 / 2 - Y 1 / X t + (392 / 625 : ℂ) / X t ^ 4)]

def actualPrefixPathJet (X : ℝ → ℂ) (t : ℝ) : PrefixState :=
  ![actualNativeSolution .upper (X t), deriv (actualNativeSolution .upper) (X t)]

def candidatePrefixPathJet (γ V : ℝ → ℂ) (t : ℝ) : PrefixState := ![γ t, V t]

lemma prefixTimedNativeRHS_lipschitz {X D : ℝ → ℂ} {t : ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hX : 1 ≤ ‖X t‖) (hD : ‖D t‖ ≤ 1200) :
    LipschitzOnWith ⟨1200 * (C + 2), by positivity⟩ (prefixTimedNativeRHS X D t)
      (closedBall (0 : PrefixState) C) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  simp only [dist_eq_norm]
  change ‖prefixTimedNativeRHS X D t y - prefixTimedNativeRHS X D t z‖ ≤
    (1200 * (C + 2)) * ‖y - z‖
  have hyn : ‖y‖ ≤ C := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hzn : ‖z‖ ≤ C := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hdy (j : Fin 2) : ‖y j - z j‖ ≤ ‖y - z‖ := norm_le_pi_norm (y - z) j
  have hy0 : ‖y 0‖ ≤ C := (norm_le_pi_norm y 0).trans hyn
  have hz0 : ‖z 0‖ ≤ C := (norm_le_pi_norm z 0).trans hzn
  have hp : ‖y 0 ^ 2 - z 0 ^ 2‖ ≤ 2 * C * ‖y - z‖ := by
    calc
      _ = ‖(y 0 - z 0) * (y 0 + z 0)‖ := by congr 1; ring
      _ = ‖y 0 - z 0‖ * ‖y 0 + z 0‖ := norm_mul _ _
      _ ≤ ‖y - z‖ * (C + C) := mul_le_mul (hdy 0)
        ((norm_add_le _ _).trans (add_le_add hy0 hz0)) (norm_nonneg _) (norm_nonneg _)
      _ = 2 * C * ‖y - z‖ := by ring
  have hXi : ‖(X t)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith : 0 < ‖X t‖)).mpr hX
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  fin_cases j
  · change ‖D t * y 1 - D t * z 1‖ ≤ _
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ 1200 * ‖y - z‖ := mul_le_mul hD (hdy 1) (norm_nonneg _) (by norm_num)
      _ ≤ 1200 * (C + 2) * ‖y - z‖ := by nlinarith [norm_nonneg (y - z)]
  · change ‖D t * (y 0 + y 0 ^ 2 / 2 - y 1 / X t + (392 / 625 : ℂ) / X t ^ 4) -
        D t * (z 0 + z 0 ^ 2 / 2 - z 1 / X t + (392 / 625 : ℂ) / X t ^ 4)‖ ≤ _
    have he : D t * (y 0 + y 0 ^ 2 / 2 - y 1 / X t + (392 / 625 : ℂ) / X t ^ 4) -
        D t * (z 0 + z 0 ^ 2 / 2 - z 1 / X t + (392 / 625 : ℂ) / X t ^ 4) =
        D t * ((y 0 - z 0) + (y 0 ^ 2 - z 0 ^ 2) / 2 - (y 1 - z 1) / X t) := by ring
    rw [he, norm_mul]
    have hh : ‖(y 0 - z 0) + (y 0 ^ 2 - z 0 ^ 2) / 2 - (y 1 - z 1) / X t‖ ≤
        (C + 2) * ‖y - z‖ := by
      calc
        _ ≤ ‖(y 0 - z 0) + (y 0 ^ 2 - z 0 ^ 2) / 2‖ + ‖(y 1 - z 1) / X t‖ := norm_sub_le _ _
        _ ≤ (‖y 0 - z 0‖ + ‖(y 0 ^ 2 - z 0 ^ 2) / 2‖) + ‖(y 1 - z 1) / X t‖ := by
          gcongr
          exact norm_add_le _ _
        _ = ‖y 0 - z 0‖ + ‖y 0 ^ 2 - z 0 ^ 2‖ / 2 + ‖y 1 - z 1‖ * ‖(X t)⁻¹‖ := by
          rw [norm_div, div_eq_mul_inv (y 1 - z 1), norm_mul]
          norm_num
        _ ≤ ‖y - z‖ + (2 * C * ‖y - z‖) / 2 + ‖y - z‖ * 1 := by
          gcongr
          · exact hdy 0
          · exact hdy 1
        _ = (C + 2) * ‖y - z‖ := by ring
    calc
      _ ≤ 1200 * ((C + 2) * ‖y - z‖) :=
        mul_le_mul hD hh (norm_nonneg _) (by norm_num)
      _ = 1200 * (C + 2) * ‖y - z‖ := by ring

lemma actualPrefixPathJet_hasDerivWithinAt {X D : ℝ → ℂ} {t : ℝ} {s : Set ℝ}
    (ht : (X t) / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) (X t))
    (hX : HasDerivWithinAt X (D t) s t) :
    HasDerivWithinAt (actualPrefixPathJet X)
      (prefixTimedNativeRHS X D t (actualPrefixPathJet X t)) s t := by
  have hu := ha.differentiableAt.hasDerivAt.comp_hasDerivWithinAt t hX
  have hv := ha.deriv.differentiableAt.hasDerivAt.comp_hasDerivWithinAt t hX
  have ho := actualNativeSolution_ode .upper (X t) ht ha
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivWithinAt (fun u => actualNativeSolution .upper (X u))
      (D t * deriv (actualNativeSolution .upper) (X t)) s t
    convert hu using 1
    · rfl
    · ring
  · change HasDerivWithinAt (fun u => deriv (actualNativeSolution .upper) (X u))
      (D t * (actualNativeSolution .upper (X t) + actualNativeSolution .upper (X t) ^ 2 / 2 -
        deriv (actualNativeSolution .upper) (X t) / X t + (392 / 625 : ℂ) / X t ^ 4)) s t
    convert hv using 1
    · rfl
    · linear_combination -D t * ho

set_option maxHeartbeats 800000 in
-- Compact-prefix uniqueness and the first-pole argument have nested local derivatives.
/-- A constructed ordinary candidate is the same actual solution on the
whole interval. Its regularity is concluded, not assumed along the path. -/
theorem actual_upper_identify_continuous_path (X D γ V : ℝ → ℂ)
    (hX : Continuous X) (hc : ContinuousOn (candidatePrefixPathJet γ V) (Icc (0 : ℝ) 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, X t / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (hXn : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ ‖X t‖)
    (hDn : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ 1200)
    (hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 7)
    (hcn : ∀ t ∈ Icc (0 : ℝ) 1, ‖candidatePrefixPathJet γ V t‖ ≤ 40)
    (hXd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (D t) (Icc (0 : ℝ) 1) t)
    (hcd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (candidatePrefixPathJet γ V)
        (prefixTimedNativeRHS X D t (candidatePrefixPathJet γ V t)) (Icc (0 : ℝ) 1) t)
    (ha0 : AnalyticAt ℂ (actualNativeSolution .upper) (X 0))
    (h0 : actualPrefixPathJet X 0 = candidatePrefixPathJet γ V 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (actualNativeSolution .upper) (X t) ∧
      actualPrefixPathJet X t = candidatePrefixPathJet γ V t := by
  have hright {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t :=
    mem_of_superset (Icc_mem_nhdsGE ht.2) (fun u hu => ⟨ht.1.trans hu.1, hu.2⟩)
  have hprefix (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
      (hreg : ∀ t ∈ Icc (0 : ℝ) a, AnalyticAt ℂ (actualNativeSolution .upper) (X t)) :
      EqOn (actualPrefixPathJet X) (candidatePrefixPathJet γ V) (Icc (0 : ℝ) a) := by
    have subI : Icc (0 : ℝ) a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ha.2
    have hy : ContinuousOn (actualPrefixPathJet X) (Icc (0 : ℝ) a) := by
      intro t ht
      exact ((actualPrefixPathJet_hasDerivWithinAt (hs t (subI ht)) (hreg t ht)
        (hXd t (subI ht))).mono subI).continuousWithinAt
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
    let C := max C₀ 40
    have hC : 0 ≤ C := le_trans (by norm_num : (0 : ℝ) ≤ 40) (le_max_right _ _)
    have haC (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) :
        actualPrefixPathJet X t ∈ closedBall (0 : PrefixState) C := by
      rw [mem_closedBall, dist_zero_right]
      exact (hC₀ t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _)
    have hcC (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) :
        candidatePrefixPathJet γ V t ∈ closedBall (0 : PrefixState) C := by
      rw [mem_closedBall, dist_zero_right]
      exact (hcn t (subI ⟨ht.1, ht.2.le⟩)).trans (le_max_right _ _)
    apply ODE_solution_unique_of_mem_Icc_right
      (s := fun _ => closedBall (0 : PrefixState) C)
      (K := ⟨1200 * (C + 2), by positivity⟩)
      (fun t ht => prefixTimedNativeRHS_lipschitz hC (hXn t (subI ⟨ht.1, ht.2.le⟩))
        (hDn t (subI ⟨ht.1, ht.2.le⟩))) hy
      (fun t ht => (actualPrefixPathJet_hasDerivWithinAt (hs t (subI ⟨ht.1, ht.2.le⟩))
        (hreg t ⟨ht.1, ht.2.le⟩) (hXd t (subI ⟨ht.1, ht.2.le⟩))).mono_of_mem_nhdsWithin
          (hright ⟨ht.1, ht.2.trans_le ha.2⟩)) haC (hc.mono subI)
      (fun t ht => (hcd t (subI ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
        (hright ⟨ht.1, ht.2.trans_le ha.2⟩)) hcC h0
  let good : Set ℝ := {t | AnalyticAt ℂ (actualNativeSolution .upper) (X t)}
  have hg : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact hX.continuousAt.tendsto.eventually ht.eventually_analyticAt
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ good := by
    by_contra hn
    have hne : (Icc (0 : ℝ) 1 \ good).Nonempty := by
      push Not at hn
      obtain ⟨t, ht, hbad⟩ := hn
      exact ⟨t, ht, hbad⟩
    obtain ⟨a, ha⟩ := (isCompact_Icc.diff hg).exists_isLeast hne
    have hai : a ∈ Icc (0 : ℝ) 1 := ha.1.1
    have habad := ha.1.2
    have ha0 : 0 < a := by
      have hn0 : a ≠ 0 := by
        intro he
        apply habad
        simpa only [good, Set.mem_ofPred_eq, he] using ha0
      exact lt_of_le_of_ne hai.1 (Ne.symm hn0)
    have hprior (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hta : t < a) : t ∈ good := by
      by_contra hbad
      have hm := ha.2 (show t ∈ Icc (0 : ℝ) 1 \ good from ⟨ht, hbad⟩)
      linarith
    have hbounded : ∀ᶠ t : ℝ in 𝓝[<] a, ‖actualNativeSolution .upper (X t)‖ ≤ 7 := by
      filter_upwards [Ioo_mem_nhdsLT ha0] with t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hai.2⟩
      have heq := hprefix t htI (fun u hu => hprior u ⟨hu.1, hu.2.trans htI.2⟩
        (hu.2.trans_lt ht.2)) ⟨ht.1.le, le_rfl⟩
      have he0 := congrArg (fun y : PrefixState => y 0) heq
      change actualNativeSolution .upper (X t) = γ t at he0
      rw [he0]
      exact hγn t htI
    have hpunct : Tendsto X (𝓝[<] a) (𝓝[≠] (X a)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ha0] with t ht
      change X t ≠ X a
      intro heq
      have hp := hprior t ⟨ht.1.le, ht.2.le.trans hai.2⟩ ht.2
      apply habad
      simpa only [good, Set.mem_ofPred_eq, heq] using hp
    exact habad (actual_upper_analytic_of_filter_bounded (X a) (hs a hai) X hpunct 7 hbounded)
  intro t ht
  exact ⟨hall t ht, hprefix 1 ⟨by norm_num, le_rfl⟩ hall ht⟩

end WP.Analysis.PainlevePositivePrefix
