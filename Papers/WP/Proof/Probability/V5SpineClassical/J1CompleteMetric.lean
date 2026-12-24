import Papers.WP.Proof.Probability.V5SpineClassical.J1Opens
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UnitInterval

/-! A clock with logarithmic distortion at most r has all its secant
slopes in [exp (-r), exp r]. The metric using these clocks is complete:
summable distortion gives a limiting invertible clock and uniform
càdlàg convergence along transported paths. Finite oscillation cuts
identify its topology with the literal J1 topology. -/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal

namespace WP.Probability.SpineClassical
open SpineClassicalProposal

private def clockSlopeBound (τ : TimeChange) (r : ℝ) : Prop :=
  ∀ s t : Time, s ≤ t →
    Real.exp (-r)*(t.val-s.val) ≤ (τ t).val-(τ s).val ∧
      (τ t).val-(τ s).val ≤ Real.exp r*(t.val-s.val)

private lemma clockSlopeBound_id {r : ℝ} (hr : 0 ≤ r) :
    clockSlopeBound (OrderIso.refl Time) r := by
  intro s t hst
  have hΔ : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hl : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hu : 1 ≤ Real.exp r := Real.one_le_exp_iff.mpr hr
  simp only [OrderIso.refl_apply]
  exact ⟨by simpa using mul_le_mul_of_nonneg_right hl hΔ,
    by simpa using mul_le_mul_of_nonneg_right hu hΔ⟩

private lemma clockSlopeBound_mono {τ : TimeChange} {r q : ℝ}
    (h : clockSlopeBound τ r) (hrq : r ≤ q) : clockSlopeBound τ q := by
  intro s t hst
  have hΔ : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hrq)) hΔ).trans (h s t hst).1,
    (h s t hst).2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrq) hΔ)⟩

private lemma clockSlopeBound_inv {τ : TimeChange} {r : ℝ}
    (h : clockSlopeBound τ r) : clockSlopeBound τ.symm r := by
  intro s t hst
  have h' := h (τ.symm s) (τ.symm t) (τ.symm.monotone hst)
  simp only [OrderIso.apply_symm_apply] at h'
  constructor
  · calc
      _ ≤ Real.exp (-r) * (Real.exp r*((τ.symm t).val-(τ.symm s).val)) :=
        mul_le_mul_of_nonneg_left h'.2 (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · calc
      _ = Real.exp r * (Real.exp (-r)*((τ.symm t).val-(τ.symm s).val)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h'.1 (Real.exp_pos _).le

private lemma clockSlopeBound_trans {τ σ : TimeChange} {r q : ℝ}
    (h : clockSlopeBound τ r) (h' : clockSlopeBound σ q) :
    clockSlopeBound (τ.trans σ) (q+r) := by
  intro s t hst
  have hΔ := h s t hst
  have hΔ' := h' (τ s) (τ t) (τ.monotone hst)
  simp only [OrderIso.trans_apply]
  constructor
  · calc
      _ = Real.exp (-q) * (Real.exp (-r)*(t.val-s.val)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_rev, add_comm (-r) (-q)]
      _ ≤ Real.exp (-q)*((τ t).val-(τ s).val) :=
        mul_le_mul_of_nonneg_left hΔ.1 (Real.exp_pos _).le
      _ ≤ _ := hΔ'.1
  · calc
      _ ≤ Real.exp q * ((τ t).val-(τ s).val) := hΔ'.2
      _ ≤ Real.exp q * (Real.exp r*(t.val-s.val)) :=
        mul_le_mul_of_nonneg_left hΔ.2 (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]

private lemma unitClock_zero (τ : TimeChange) :
    (τ (⟨0, by norm_num⟩ : Time)).val = 0 := by
  let zeroTime : Time := ⟨0,by norm_num⟩
  have h : zeroTime ≤ τ.symm zeroTime := (τ.symm zeroTime).property.1
  have hu : τ zeroTime ≤ zeroTime := by simpa using τ.monotone h
  exact le_antisymm hu (τ zeroTime).property.1

private def clockShiftBound (r : ℝ) : ℝ :=
  max (1-Real.exp (-r)) (Real.exp r-1)

private lemma clockShiftBound_tendsto_zero :
    Tendsto clockShiftBound (𝓝 0) (𝓝 0) := by
  have h : Continuous clockShiftBound := by
    unfold clockShiftBound
    fun_prop
  simpa [clockShiftBound] using h.continuousAt.tendsto (x := (0:ℝ))

private lemma clockSlopeBound_shifts {τ : TimeChange} {r : ℝ} (hr : 0 ≤ r)
    (h : clockSlopeBound τ r) (t : Time) :
    |(τ t).val - t.val| ≤ clockShiftBound r := by
  let z : Time := ⟨0,by norm_num⟩
  have h' := h z t t.property.1
  change Real.exp (-r)*(t.val-0) ≤ (τ t).val-(τ z).val ∧
    (τ t).val-(τ z).val ≤ Real.exp r*(t.val-0) at h'
  rw [show (τ z).val = 0 from unitClock_zero τ,sub_zero,sub_zero] at h'
  have hL : 0 ≤ 1-Real.exp (-r) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  have hU : 0 ≤ Real.exp r-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hr)
  have heL := mul_le_mul_of_nonneg_left t.property.2 hL
  have heU := mul_le_mul_of_nonneg_left t.property.2 hU
  apply abs_le.mpr
  constructor
  · have hb := le_max_left (1-Real.exp (-r)) (Real.exp r-1)
    dsimp [clockShiftBound]
    nlinarith [h'.1]
  · have hb := le_max_right (1-Real.exp (-r)) (Real.exp r-1)
    dsimp [clockShiftBound]
    nlinarith [h'.2]

private def strongMatch (x y : Path) (r : ℝ) : Prop :=
  ∃ τ : TimeChange, clockSlopeBound τ r ∧ ∀ t : Time, |x.val (τ t)-y.val t| ≤ r

private lemma strongMatch_inv {x y : Path} {r : ℝ} (h : strongMatch x y r) :
    strongMatch y x r := by
  obtain ⟨τ,hτ,hPath⟩ := h
  refine ⟨τ.symm,clockSlopeBound_inv hτ,fun t => ?_⟩
  simpa only [OrderIso.apply_symm_apply,abs_sub_comm] using hPath (τ.symm t)

private lemma strongMatch_trans {x y z : Path} {r q : ℝ}
    (h : strongMatch x y r) (h' : strongMatch y z q) : strongMatch x z (r+q) := by
  obtain ⟨τ,hτ,hPath⟩ := h
  obtain ⟨σ,hσ,hPath'⟩ := h'
  refine ⟨σ.trans τ,clockSlopeBound_trans hσ hτ,fun t => ?_⟩
  exact (abs_sub_le (x.val (τ (σ t))) (y.val (σ t)) (z.val t)).trans
    (add_le_add (hPath (σ t)) (hPath' t))

private def strongCosts (x y : Path) : Set ℝ := {r | 0 ≤ r ∧ strongMatch x y r}
private def strongDistance (x y : Path) : ℝ := sInf (strongCosts x y)

private lemma strongCosts_nonempty (x y : Path) : (strongCosts x y).Nonempty := by
  have hBound (p : Path) : Bornology.IsBounded (range p.val) := by
    rw [← image_univ]
    exact isBounded_image_of_isCadlag_of_isCompact p.cadlag isCompact_univ
  obtain ⟨Cx,hx⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hBound x)
  obtain ⟨Cy,hy⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hBound y)
  let r := max 0 (Cx+Cy)
  have hr : 0 ≤ r := le_max_left _ _
  refine ⟨r,hr,OrderIso.refl Time,clockSlopeBound_id hr,?_⟩
  intro t
  have hx' := hx (mem_range_self t)
  have hy' := hy (mem_range_self t)
  calc
    |x.val ((OrderIso.refl Time) t)-y.val t| = dist (x.val t) (y.val t) := by simp [Real.dist_eq]
    _ ≤ dist (x.val t) (0:ℝ) + dist (0:ℝ) (y.val t) := dist_triangle _ _ _
    _ ≤ Cx+Cy := add_le_add hx' (by simpa [dist_comm] using hy')
    _ ≤ r := le_max_right _ _

private lemma strongCosts_bddBelow (x y : Path) : BddBelow (strongCosts x y) :=
  ⟨0,fun _ hr => hr.1⟩

private lemma strongDistance_nonneg (x y : Path) : 0 ≤ strongDistance x y :=
  le_csInf (strongCosts_nonempty _ _) (fun _ hr => hr.1)

private lemma strongDistance_le_of_match {x y : Path} {r : ℝ} (hr : 0 ≤ r)
    (h : strongMatch x y r) : strongDistance x y ≤ r :=
  csInf_le (strongCosts_bddBelow _ _) ⟨hr,h⟩

private lemma exists_strongCost_lt {x y : Path} {r : ℝ} (h : strongDistance x y < r) :
    ∃ b ∈ strongCosts x y, b < r := by
  by_contra! hbad
  exact (not_le_of_gt h) (le_csInf (strongCosts_nonempty _ _) hbad)

private lemma strongDistance_self (x : Path) : strongDistance x x = 0 := by
  apply le_antisymm _ (strongDistance_nonneg _ _)
  exact strongDistance_le_of_match le_rfl ⟨OrderIso.refl Time,clockSlopeBound_id le_rfl,by simp⟩

private lemma strongDistance_comm (x y : Path) : strongDistance x y = strongDistance y x := by
  unfold strongDistance
  congr 1
  ext r
  exact ⟨fun h => ⟨h.1,strongMatch_inv h.2⟩,fun h => ⟨h.1,strongMatch_inv h.2⟩⟩

private lemma strongDistance_triangle (x y z : Path) :
    strongDistance x z ≤ strongDistance x y + strongDistance y z := by
  by_contra! hBad
  let ε := (strongDistance x z - (strongDistance x y + strongDistance y z))/3
  have hε : 0 < ε := div_pos (sub_pos.mpr hBad) (by norm_num)
  obtain ⟨r,hr,hr'⟩ := exists_strongCost_lt (lt_add_of_pos_right (strongDistance x y) hε)
  obtain ⟨q,hq,hq'⟩ := exists_strongCost_lt (lt_add_of_pos_right (strongDistance y z) hε)
  have h := strongDistance_le_of_match (add_nonneg hr.1 hq.1) (strongMatch_trans hr.2 hq.2)
  dsimp [ε] at hr' hq'
  linarith

private lemma strongMatch_controls_j1 {x y : Path} {r : ℝ} (hr : 0 ≤ r)
    (h : strongMatch x y r) : j1EDist x y ≤ ENNReal.ofReal (max r (clockShiftBound r)) := by
  obtain ⟨τ,hτ,hPath⟩ := h
  apply (iInf_le (fun σ => max (clockError σ) (matchingError x y σ)) τ).trans
  apply max_le
  · apply iSup_le
    intro t
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((clockSlopeBound_shifts hr hτ t).trans (le_max_right _ _))
  · apply iSup_le
    intro t
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((hPath t).trans (le_max_left _ _))

private lemma strongDistance_separates {x y : Path} (h : strongDistance x y = 0) : x = y := by
  have hsmall : Tendsto (fun r : ℝ => ENNReal.ofReal (max r (clockShiftBound r))) (𝓝 0) (𝓝 0) := by
    simpa only [max_self, ENNReal.ofReal_zero, id_eq] using ENNReal.tendsto_ofReal
      (tendsto_id.max clockShiftBound_tendsto_zero)
  let r (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hR (n : ℕ) : 0<r n := by dsimp [r]; positivity
  have hrlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcost (n : ℕ) := exists_strongCost_lt (h.symm ▸ hR n : strongDistance x y < r n)
  choose b hb hb' using hcost
  have hblim : Tendsto b atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrlim
      (fun n => (hb n).1) (fun n => (hb' n).le)
  have hzero : j1EDist x y ≤ 0 :=
    ge_of_tendsto' (hsmall.comp hblim) (fun n => strongMatch_controls_j1 (hb n).1 (hb n).2)
  obtain ⟨m,hm,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  have hE : edist x y = j1EDist x y := congrFun (congrFun hm x) y
  exact edist_eq_zero.mp (hE.trans (le_antisymm hzero zero_le))


private theorem cadlag_comp_clock {f : Time → ℝ} (hf : IsCadlag f) (τ : TimeChange) :
    IsCadlag (f ∘ τ) := by
  have hCont := τ.toHomeomorph.continuous
  constructor
  · intro t
    have hτ : Tendsto τ (𝓝[>] t) (𝓝[>] (τ t)) :=
      hCont.continuousWithinAt.tendsto_nhdsWithin (fun _ hs => τ.strictMono hs)
    exact (hf.1 (τ t)).tendsto.comp hτ
  · intro t
    have hτ : Tendsto τ (𝓝[<] t) (𝓝[<] (τ t)) :=
      hCont.continuousWithinAt.tendsto_nhdsWithin (fun _ hs => τ.strictMono hs)
    obtain ⟨l,hl⟩ := hf.2 (τ t)
    exact ⟨l,hl.comp hτ⟩

private theorem cadlag_of_uniform_limit {f : ℕ → Time → ℝ} {g : Time → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hu : ∀ ε>0, ∃ N, ∀ n≥N, ∀ t, dist (f n t) (g t) < ε) :
    IsCadlag g := by
  constructor
  · intro t
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    have hThird : 0 < ε/3 := by positivity
    obtain ⟨n,hn⟩ := hu (ε/3) hThird
    obtain ⟨δ,hδ,hLocal⟩ := Metric.continuousWithinAt_iff.mp ((hf n).1 t) (ε/3) hThird
    refine ⟨δ,hδ,fun s hs hdist => ?_⟩
    have h1 := hn n le_rfl s
    have h2 := hLocal hs hdist
    have h3 := hn n le_rfl t
    have hT₁ := dist_triangle (g s) (f n s) (g t)
    have hT₂ := dist_triangle (f n s) (f n t) (g t)
    rw [dist_comm (g s) (f n s)] at hT₁
    linarith
  · intro t
    by_cases hnb : (𝓝[<] t).NeBot
    · let : (𝓝[<] t).NeBot := hnb
      choose l hL using (fun n => (hf n).2 t)
      have hCauchy : CauchySeq l := by
        apply Metric.cauchySeq_iff.mpr
        intro ε hε
        have hFour : 0<ε/4 := by positivity
        obtain ⟨N,hN⟩ := hu (ε/4) hFour
        refine ⟨N,fun m hm n hn => ?_⟩
        have hd : Tendsto (fun u => dist (f m u) (f n u)) (𝓝[<] t) (𝓝 (dist (l m) (l n))) :=
          (hL m).dist (hL n)
        have hBound : dist (l m) (l n) ≤ ε/2 := le_of_tendsto' hd (fun u => by
          have htri := dist_triangle (f m u) (g u) (f n u)
          rw [dist_comm (g u) (f n u)] at htri
          linarith [hN m hm u,hN n hn u])
        linarith
      obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hCauchy
      refine ⟨a,Metric.tendsto_nhds.mpr ?_⟩
      intro ε hε
      have hThird : 0 < ε/3 := by positivity
      obtain ⟨N,hN⟩ := hu (ε/3) hThird
      obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp ha (ε/3) hThird
      let k := max N M
      have hka := hM k (le_max_right _ _)
      filter_upwards [Metric.tendsto_nhds.mp (hL k) (ε/3) hThird] with u hu
      have hu₁ := hN k (le_max_left _ _) u
      have htri := dist_triangle (g u) (f k u) a
      have htri' := dist_triangle (f k u) (l k) a
      rw [dist_comm (g u) (f k u)] at htri
      linarith
    · exact ⟨0,by rw [not_neBot.mp hnb]; exact tendsto_bot⟩


@[instance_reducible] private def slopeEMetric : EMetricSpace Path where
  toPseudoEMetricSpace := PseudoEMetricSpace.ofEDist (fun x y => ENNReal.ofReal (strongDistance x y))
    (fun x => by rw [strongDistance_self,ENNReal.ofReal_zero])
    (fun x y => congrArg ENNReal.ofReal (strongDistance_comm x y))
    (fun x y z => by
      rw [← ENNReal.ofReal_add (strongDistance_nonneg x y) (strongDistance_nonneg y z)]
      exact ENNReal.ofReal_le_ofReal (strongDistance_triangle x y z))
  eq_of_edist_eq_zero := fun {x y} h =>
    strongDistance_separates (le_antisymm (ENNReal.ofReal_eq_zero.mp h) (strongDistance_nonneg x y))

@[instance_reducible] private def slopeMetric : MetricSpace Path :=
  @EMetricSpace.toMetricSpace Path slopeEMetric (fun _ _ => ENNReal.ofReal_ne_top)

private lemma slopeMetric_dist (x y : Path) :
    @dist Path slopeMetric.toDist x y = strongDistance x y := by
  exact ENNReal.toReal_ofReal (strongDistance_nonneg x y)

private lemma clockShiftBound_mono : Monotone clockShiftBound := by
  intro r s hrs
  exact max_le_max (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hrs)) _)
    (sub_le_sub_right (Real.exp_le_exp.mpr hrs) _)

private lemma unitClock_one (τ : TimeChange) :
    (τ (⟨1, by norm_num⟩ : Time)).val = 1 := by
  let topTime : Time := ⟨1,by norm_num⟩
  have h : τ.symm topTime ≤ topTime := (τ.symm topTime).property.2
  have hu : topTime ≤ τ topTime := by simpa using τ.monotone h
  exact le_antisymm (τ topTime).property.2 hu

private theorem slopeMetric_complete : @CompleteSpace Path slopeMetric.toUniformSpace := by
  let : MetricSpace Path := slopeMetric
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hCauchy
  let e (n : ℕ) : ℝ := (1/2)^n
  let ρ (n : ℕ) : ℝ := 2*e n
  have he (n : ℕ) : 0 < e n := pow_pos (by norm_num) _
  have hρpos (n : ℕ) : 0 ≤ ρ n := mul_nonneg (by norm_num) (he n).le
  have hρstep (n : ℕ) : ρ (n+1) + e n = ρ n := by
    simp only [ρ,e,pow_succ]
    ring
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num : (1/2:ℝ) < 1)).const_mul 2
  have hρanti : Antitone ρ := antitone_nat_of_succ_le (fun n => by
    linarith [hρstep n,he n])
  have hC (k : ℕ) := Metric.cauchySeq_iff.mp hCauchy (e k) (he k)
  choose N hN using hC
  let ψ : ℕ → ℕ := Nat.rec (N 0) (fun k p => max (p+1) (N (k+1)))
  have hψ (k : ℕ) : N k ≤ ψ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hStrict : StrictMono ψ := strictMono_nat_of_lt_succ (fun k => by
    change ψ k < max (ψ k+1) _
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _))
  have hSmall (k : ℕ) : strongDistance (x (ψ (k+1))) (x (ψ k)) < e k := by
    rw [← slopeMetric_dist]
    exact hN k (ψ (k+1)) ((hψ k).trans (hStrict.monotone (Nat.le_succ k))) (ψ k) (hψ k)
  have hMatch (k : ℕ) : strongMatch (x (ψ (k+1))) (x (ψ k)) (e k) := by
    obtain ⟨a,ha,hae⟩ := exists_strongCost_lt (hSmall k)
    obtain ⟨τ,hτ,hY⟩ := ha.2
    exact ⟨τ,clockSlopeBound_mono hτ hae.le,fun t => (hY t).trans hae.le⟩
  choose τ hτ hY using hMatch
  let φ : ℕ → TimeChange := Nat.rec (OrderIso.refl Time) (fun k f => f.trans (τ k))
  let z (n : ℕ) (t : Time) : ℝ := (x (ψ n)).val (φ n t)
  have zCadlag (n : ℕ) : IsCadlag (z n) := cadlag_comp_clock (x (ψ n)).cadlag (φ n)
  have zStep (n : ℕ) (t : Time) : |z (n+1) t-z n t| ≤ e n := hY n (φ n t)
  have hRel (n m : ℕ) (hnm : n ≤ m) :
      ∃ σ : TimeChange, φ m = (φ n).trans σ ∧ clockSlopeBound σ (ρ n-ρ m) ∧
        ∀ t : Time, |z m t-z n t| ≤ ρ n-ρ m := by
    induction m, hnm using Nat.le_induction with
    | base =>
      refine ⟨OrderIso.refl Time,by ext t; rfl,?_,?_⟩
      · rw [sub_self]
        exact clockSlopeBound_id le_rfl
      · simp
    | succ m hnm ih =>
      obtain ⟨σ,hRel,hBound,hZ⟩ := ih
      refine ⟨σ.trans (τ m),?_,?_,fun t => ?_⟩
      · change (φ m).trans (τ m) = (φ n).trans (σ.trans (τ m))
        rw [hRel]
        ext t
        rfl
      · have heq : ρ n-ρ (m+1) = e m+(ρ n-ρ m) := by linarith [hρstep m]
        rw [heq]
        exact clockSlopeBound_trans hBound (hτ m)
      · have h := (abs_sub_le (z (m+1) t) (z m t) (z n t)).trans
          (add_le_add (zStep m t) (hZ t))
        linarith [hρstep m]
  have hPhiDiff (n m : ℕ) (hnm : n ≤ m) (t : Time) :
      dist (φ m t) (φ n t) ≤ clockShiftBound (ρ n) := by
    obtain ⟨σ,hcomp,hSlope,_⟩ := hRel n m hnm
    rw [hcomp,OrderIso.trans_apply]
    change dist (σ (φ n t)).val (φ n t).val ≤ _
    rw [Real.dist_eq]
    exact (clockSlopeBound_shifts (sub_nonneg.mpr (hρanti hnm)) hSlope _).trans
      (clockShiftBound_mono (sub_le_self _ (hρpos m)))
  have hZDiff (n m : ℕ) (hnm : n ≤ m) (t : Time) : dist (z m t) (z n t) ≤ ρ n := by
    obtain ⟨_,_,_,h⟩ := hRel n m hnm
    rw [Real.dist_eq]
    exact (h t).trans (sub_le_self _ (hρpos m))
  have hΦ₀ : Tendsto (fun n => clockShiftBound (ρ n)) atTop (𝓝 0) := clockShiftBound_tendsto_zero.comp hρlim
  have hΦC (t : Time) : CauchySeq (fun n => φ n t) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hΦ₀.eventually_lt_const hε)
    exact ⟨N,fun n hn => (hPhiDiff N n hn t).trans_lt (hN N le_rfl)⟩
  have hZC (t : Time) : CauchySeq (fun n => z n t) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hρlim.eventually_lt_const hε)
    exact ⟨N,fun n hn => (hZDiff N n hn t).trans_lt (hN N le_rfl)⟩
  choose f hf using (fun t => cauchySeq_tendsto_of_complete (hΦC t))
  choose g hg using (fun t => cauchySeq_tendsto_of_complete (hZC t))
  have hPhiReal (t : Time) : Tendsto (fun n => (φ n t).val) atTop (𝓝 (f t).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hf t)
  have hZFinal (n : ℕ) (t : Time) : dist (z n t) (g t) ≤ ρ n := by
    have hD := ((hg t).dist (tendsto_const_nhds (x := z n t)))
    have h := le_of_tendsto hD ((eventually_ge_atTop n).mono (fun m hm => hZDiff n m hm t))
    exact dist_comm (g t) (z n t) ▸ h
  have gCadlag : IsCadlag g := cadlag_of_uniform_limit zCadlag (by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hρlim.eventually_lt_const hε)
    exact ⟨N,fun n hn t => (hZFinal n t).trans_lt (hN n hn)⟩)
  have hPhiRel (n : ℕ) (s t : Time) (hst : s ≤ t) :
      Real.exp (-ρ n)*((φ n t).val-(φ n s).val) ≤ (f t).val-(f s).val ∧
      (f t).val-(f s).val ≤ Real.exp (ρ n)*((φ n t).val-(φ n s).val) := by
    have hD := (hPhiReal t).sub (hPhiReal s)
    have hRates (m : ℕ) (hm : n ≤ m) :
        Real.exp (-ρ n)*((φ n t).val-(φ n s).val) ≤ (φ m t).val-(φ m s).val ∧
        (φ m t).val-(φ m s).val ≤ Real.exp (ρ n)*((φ n t).val-(φ n s).val) := by
      obtain ⟨σ,hcomp,hSlope,_⟩ := hRel n m hm
      rw [hcomp]
      exact (clockSlopeBound_mono hSlope (sub_le_self _ (hρpos m))) _ _
        ((φ n).monotone hst)
    exact ⟨ge_of_tendsto hD ((eventually_ge_atTop n).mono (fun m hm => (hRates m hm).1)),
      le_of_tendsto hD ((eventually_ge_atTop n).mono (fun m hm => (hRates m hm).2))⟩
  have hFstrict : StrictMono f := by
    intro s t hst
    have hRate := (hPhiRel 0 s t hst.le).1
    change Real.exp (-ρ 0)*(t.val-s.val) ≤ _ at hRate
    change (f s).val < (f t).val
    exact sub_pos.mp ((mul_pos (Real.exp_pos _) (sub_pos.mpr
      (show s.val < t.val from hst))).trans_le hRate)
  have hfContinuous : Continuous (fun t => (f t).val) := by
    have hL : LipschitzWith ⟨Real.exp (ρ 0),(Real.exp_pos _).le⟩ (fun t => (f t).val) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rcases le_total s t with hst | hts
      · rw [dist_comm (f s).val (f t).val,dist_comm s t, Real.dist_eq]
        change |(f t).val-(f s).val| ≤ Real.exp (ρ 0)*|(t.val-s.val)|
        rw [abs_of_nonneg (sub_nonneg.mpr (show (f s).val ≤ (f t).val from hFstrict.monotone hst)),
          abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from hst))]
        have h' := (hPhiRel 0 s t hst).2
        change (f t).val-(f s).val ≤ Real.exp (ρ 0)*(t.val-s.val) at h'
        exact h'
      · rw [Real.dist_eq]
        change |(f s).val-(f t).val| ≤ Real.exp (ρ 0)*|(s.val-t.val)|
        rw [abs_of_nonneg (sub_nonneg.mpr (show (f t).val ≤ (f s).val from hFstrict.monotone hts)),
          abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from hts))]
        have h' := (hPhiRel 0 t s hts).2
        change (f s).val-(f t).val ≤ Real.exp (ρ 0)*(s.val-t.val) at h'
        exact h'
    exact hL.continuous
  let zeroT : Time := ⟨0,by norm_num⟩
  let topT : Time := ⟨1,by norm_num⟩
  have hf0 : (f zeroT).val = 0 :=
    tendsto_nhds_unique (hPhiReal zeroT) (by simpa only [zeroT,unitClock_zero] using tendsto_const_nhds)
  have hf1 : (f topT).val = 1 :=
    tendsto_nhds_unique (hPhiReal topT) (by simpa only [topT,unitClock_one] using tendsto_const_nhds)
  have hfsurj : Function.Surjective f := by
    have hS : SurjOn (fun t => (f t).val) (univ : Set Time)
        (Icc (f zeroT).val (f topT).val) :=
      hfContinuous.continuousOn.surjOn_Icc (mem_univ zeroT) (mem_univ topT)
    rw [hf0,hf1] at hS
    intro t
    obtain ⟨s,_,hs⟩ := hS t.property
    exact ⟨s,Subtype.ext hs⟩
  let F : TimeChange := hFstrict.orderIsoOfSurjective f hfsurj
  let p : Path := ⟨g ∘ F.symm,cadlag_comp_clock gCadlag F.symm⟩
  have hFinalSlope (n : ℕ) : clockSlopeBound (F.symm.trans (φ n)) (ρ n) := by
    have h : clockSlopeBound ((φ n).symm.trans F) (ρ n) := by
      intro s t hst
      have h' := hPhiRel n ((φ n).symm s) ((φ n).symm t) ((φ n).symm.monotone hst)
      change Real.exp (-ρ n)*((φ n ((φ n).symm t)).val-(φ n ((φ n).symm s)).val) ≤
        (F ((φ n).symm t)).val-(F ((φ n).symm s)).val ∧
        (F ((φ n).symm t)).val-(F ((φ n).symm s)).val ≤
          Real.exp (ρ n)*((φ n ((φ n).symm t)).val-(φ n ((φ n).symm s)).val) at h'
      simpa only [OrderIso.apply_symm_apply,OrderIso.trans_apply] using h'
    exact clockSlopeBound_inv h
  have hD (n : ℕ) : strongDistance (x (ψ n)) p ≤ ρ n := by
    apply strongDistance_le_of_match (hρpos n)
    refine ⟨F.symm.trans (φ n),hFinalSlope n,fun t => ?_⟩
    have h := hZFinal n (F.symm t)
    rw [Real.dist_eq] at h
    exact h
  have hT : Tendsto (x ∘ ψ) atTop (@nhds Path slopeMetric.toUniformSpace.toTopologicalSpace p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hρlim
    · exact fun _ => dist_nonneg
    · intro n
      change dist (x (ψ n)) p ≤ ρ n
      rw [slopeMetric_dist]
      exact hD n
  exact ⟨p,tendsto_nhds_of_cauchySeq_of_subseq hCauchy hStrict.tendsto_atTop hT⟩


private theorem finite_clock_shift_of_slope (F : Finset Time) (d : Time → ℝ) (r η ζ : ℝ)
    (hr : 0 < r) (hη : 0 ≤ η) (hζ : 0 < ζ)
    (hEdges : ∀ c ∈ F, r ≤ c.val ∧ r ≤ 1-c.val)
    (hSep : ∀ c ∈ F, ∀ e ∈ F, c ≠ e → 2*r ≤ |c.val-e.val|)
    (hOff : ∀ c ∈ F, |d c| ≤ (min (1-Real.exp (-ζ)) (Real.exp ζ-1)/2)*r ∧ |d c| ≤ η) :
    ∃ τ : TimeChange, clockSlopeBound τ ζ ∧
      (∀ c ∈ F, (τ c).val=c.val+d c) ∧ ∀ t : Time, |(τ t).val-t.val| ≤ η := by
  let k : ℝ := min (1-Real.exp (-ζ)) (Real.exp ζ-1)/2
  have hk : 0 ≤ k := by
    dsimp [k]
    apply div_nonneg _ (by norm_num)
    exact le_min (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hζ.le)))
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hζ.le))
  have hKlower : Real.exp (-ζ) ≤ 1-2*k := by
    have h := min_le_left (1-Real.exp (-ζ)) (Real.exp ζ-1)
    dsimp [k]
    linarith
  have hKupper : 1+2*k ≤ Real.exp ζ := by
    have h := min_le_right (1-Real.exp (-ζ)) (Real.exp ζ-1)
    dsimp [k]
    linarith
  let Splus := nonnegativeTentSum F r (fun c => max (d c) 0)
  let Sminus := nonnegativeTentSum F r (fun c => max (-d c) 0)
  let S (x : ℝ) := Splus x-Sminus x
  have hP (c : Time) (hc : c ∈ F) :
      0 ≤ max (d c) 0 ∧ max (d c) 0 ≤ k*r ∧ max (d c) 0 ≤ η :=
    ⟨le_max_right _ _,max_le ((le_abs_self _).trans (hOff c hc).1) (mul_nonneg hk hr.le),
      max_le ((le_abs_self _).trans (hOff c hc).2) hη⟩
  have hM (c : Time) (hc : c ∈ F) :
      0 ≤ max (-d c) 0 ∧ max (-d c) 0 ≤ k*r ∧ max (-d c) 0 ≤ η :=
    ⟨le_max_right _ _,max_le ((neg_le_abs _).trans (hOff c hc).1) (mul_nonneg hk hr.le),
      max_le ((neg_le_abs _).trans (hOff c hc).2) hη⟩
  obtain ⟨hBp,hLp,hVp,hZp,hOp,hCp⟩ := nonnegativeTentSum_bounds F r k η hr hk hη _ hEdges hSep hP
  obtain ⟨hBm,hLm,hVm,hZm,hOm,hCm⟩ := nonnegativeTentSum_bounds F r k η hr hk hη _ hEdges hSep hM
  have hLip (x y : ℝ) : |S x-S y| ≤ (2*k)*|x-y| := by
    change |Splus x-Sminus x-(Splus y-Sminus y)| ≤ _
    rw [show Splus x-Sminus x-(Splus y-Sminus y) =
      (Splus x-Splus y)-(Sminus x-Sminus y) by ring]
    have hTri : |(Splus x-Splus y)-(Sminus x-Sminus y)| ≤
        |Splus x-Splus y| + |Sminus x-Sminus y| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le (Splus x-Splus y) 0 (Sminus x-Sminus y)
    have h := hTri.trans (add_le_add (hLp x y) (hLm x y))
    linarith
  let warp (x : ℝ) : ℝ := x+S x
  have hWrate {x y : ℝ} (hxy : x ≤ y) :
      Real.exp (-ζ)*(y-x) ≤ warp y-warp x ∧ warp y-warp x ≤ Real.exp ζ*(y-x) := by
    have h := hLip y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    obtain ⟨hl,hu⟩ := abs_le.mp h
    have hLower := mul_le_mul_of_nonneg_right hKlower (sub_nonneg.mpr hxy)
    have hUpper := mul_le_mul_of_nonneg_right hKupper (sub_nonneg.mpr hxy)
    dsimp [warp]
    exact ⟨by linarith,by linarith⟩
  have hWstrict : StrictMono warp := by
    intro x y hxy
    exact sub_pos.mp ((mul_pos (Real.exp_pos _) (sub_pos.mpr hxy)).trans_le (hWrate hxy.le).1)
  have hW0 : warp 0 = 0 := by dsimp [warp,S]; rw [show Splus 0=0 from hZp,show Sminus 0=0 from hZm]; norm_num
  have hW1 : warp 1 = 1 := by dsimp [warp,S]; rw [show Splus 1=0 from hOp,show Sminus 1=0 from hOm]; norm_num
  have hCW : Continuous warp := continuous_id.add (hCp.sub hCm)
  let f (x : Time) : Time := ⟨warp x.val,
    ⟨by rw [← hW0]; exact hWstrict.monotone x.property.1,
     by rw [← hW1]; exact hWstrict.monotone x.property.2⟩⟩
  have hFstrict : StrictMono f := fun _ _ hxy => hWstrict hxy
  have hFsurj : Function.Surjective f := by
    have hS : SurjOn warp (Icc 0 1) (Icc (warp 0) (warp 1)) :=
      hCW.continuousOn.surjOn_Icc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [hW0,hW1] at hS
    intro t
    obtain ⟨x,hx,he⟩ := hS t.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let τ : TimeChange := hFstrict.orderIsoOfSurjective f hFsurj
  refine ⟨τ,fun _ _ hst => hWrate hst,?_,?_⟩
  · intro c hc
    change c.val + (Splus c.val-Sminus c.val) = c.val+d c
    rw [show Splus c.val = _ from hVp c hc,show Sminus c.val = _ from hVm c hc]
    by_cases h : 0 ≤ d c
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),zero_sub,neg_neg]
  · intro t
    change |t.val + (Splus t.val-Sminus t.val)-t.val| ≤ η
    have hp : 0 ≤ Splus t.val ∧ Splus t.val ≤ η := hBp t.val
    have hm : 0 ≤ Sminus t.val ∧ Sminus t.val ≤ η := hBm t.val
    exact abs_le.mpr ⟨by linarith [hp.1,hm.2],by linarith [hm.1,hp.2]⟩

private theorem strong_close_of_literal_close (y : Path) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Path, j1EDist x y < ENNReal.ofReal δ → strongDistance x y < ε := by
  let ζ : ℝ := ε/2
  let κ : ℝ := min (1-Real.exp (-ζ)) (Real.exp ζ-1)/2
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hk : 0 < κ := by
    apply div_pos _ (by norm_num)
    exact lt_min (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hζ)))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hζ))
  obtain ⟨F,d,hd,hOsc⟩ := exists_finite_cut_oscillation y (ε/4) (by positivity)
  let I := F.filter (fun c : Time => 0<c.val ∧ c.val<1)
  obtain ⟨r,hr,hEdges,hSep⟩ := exists_clock_separation I (fun c hc => (Finset.mem_filter.mp hc).2)
  let δ := min (κ*r) (min (ε/4) (d/3))
  have hδ : 0 < δ := lt_min (mul_pos hk hr) (lt_min (by positivity) (by positivity))
  have hδr : δ ≤ κ*r := min_le_left _ _
  have hδε : δ ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d/3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,fun x hx => ?_⟩
  obtain ⟨weakClock,hweakClock⟩ := iInf_lt_iff.mp hx
  have hClock (t : Time) : |(weakClock t).val-t.val| < δ := by
    have h : edist (weakClock t).val t.val < ENNReal.ofReal δ :=
      ((le_iSup (fun u : Time => edist (weakClock u).val u.val) t).trans
        (le_max_left (clockError weakClock) (matchingError x y weakClock))).trans_lt hweakClock
    rw [edist_dist,Real.dist_eq] at h
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp h
  have hMatch (t : Time) : |x.val (weakClock t)-y.val t| < δ := by
    have h : edist (x.val (weakClock t)) (y.val t) < ENNReal.ofReal δ :=
      ((le_iSup (fun u : Time => edist (x.val (weakClock u)) (y.val u)) t).trans
        (le_max_right (clockError weakClock) (matchingError x y weakClock))).trans_lt hweakClock
    rw [edist_dist,Real.dist_eq] at h
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp h
  obtain ⟨τ,hSlope,hInt,hShift⟩ := finite_clock_shift_of_slope I (fun c => (weakClock c).val-c.val)
    r δ ζ hr hδ.le hζ hEdges hSep (fun c _ => ⟨(hClock c).le.trans hδr,(hClock c).le⟩)
  have hCuts (c : Time) (hc : c ∈ F) : τ c = weakClock c := by
    apply Subtype.ext
    by_cases h : 0<c.val ∧ c.val<1
    · rw [hInt c (Finset.mem_filter.mpr ⟨hc,h⟩)]
      ring
    · have hc' : c.val=0 ∨ c.val=1 := by
        by_contra! hn
        exact h ⟨lt_of_le_of_ne c.property.1 (Ne.symm hn.1),lt_of_le_of_ne c.property.2 hn.2⟩
      rcases hc' with h0 | h1
      · have he : c = (⟨0,by norm_num⟩ : Time) := Subtype.ext h0
        rw [he,unitClock_zero τ,unitClock_zero weakClock]
      · have he : c = (⟨1,by norm_num⟩ : Time) := Subtype.ext h1
        rw [he,unitClock_one τ,unitClock_one weakClock]
  have hAbs (t : Time) : |x.val (τ t)-y.val t| ≤ ζ := by
    let u := weakClock.symm (τ t)
    have hu : weakClock u = τ t := weakClock.apply_symm_apply (τ t)
    have hTri := abs_sub_le u.val (weakClock u).val t.val
    rw [abs_sub_comm u.val (weakClock u).val, hu] at hTri
    have hDist : dist t u < d := by
      change dist t.val u.val < d
      rw [dist_comm,Real.dist_eq]
      have hClockU := hClock u
      rw [hu] at hClockU
      linarith [hClockU,hShift t]
    have hSide (c : Time) (hc : c ∈ F) : c ≤ t ↔ c ≤ u := calc
      c ≤ t ↔ τ c ≤ τ t := τ.le_iff_le.symm
      _ ↔ weakClock c ≤ weakClock u := by rw [hCuts c hc,hu]
      _ ↔ c ≤ u := weakClock.le_iff_le
    have hOscStrong := hOsc t u hDist hSide
    rw [Real.dist_eq,abs_sub_comm] at hOscStrong
    have hMatchU := hMatch u
    rw [hu] at hMatchU
    have hTri' := abs_sub_le (x.val (τ t)) (y.val u) (y.val t)
    dsimp [ζ]
    linarith
  exact (strongDistance_le_of_match hζ.le ⟨τ,hSlope,hAbs⟩).trans_lt (by dsimp [ζ]; linarith)

private theorem literal_close_of_strong_close (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : Path, strongDistance x y < δ →
      j1EDist x y < ENNReal.ofReal ε := by
  have h : Tendsto (fun r : ℝ => max r (clockShiftBound r)) (𝓝 0) (𝓝 0) :=
    by simpa only [max_self,id_eq] using tendsto_id.max clockShiftBound_tendsto_zero
  obtain ⟨δ,hδ,hClose⟩ := Metric.tendsto_nhds_nhds.mp h ε hε
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  obtain ⟨b,hb,hb'⟩ := exists_strongCost_lt hxy
  have hb0 : 0 ≤ b := hb.1
  have hR : dist b 0 < δ := by simpa [Real.dist_eq,abs_of_nonneg hb0] using hb'
  have hBound : max b (clockShiftBound b) < ε := by
    have hB := hClose hR
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hb0.trans (le_max_left _ _))] at hB
    exact hB
  exact (strongMatch_controls_j1 hb0 hb.2).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hBound)

private theorem slopeMetric_topology :
    slopeMetric.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Path) := by
  obtain ⟨m,hm,hmt⟩ := classical_j1_literal_metric
  rw [← hmt]
  have hED (x y : Path) : ENNReal.ofReal (@dist Path m.toDist x y) = j1EDist x y := by
    rw [← @edist_dist Path m.toPseudoMetricSpace]
    exact congrFun (congrFun hm x) y
  apply le_antisymm
  · apply TopologicalSpace.le_def.mpr
    intro U hU
    have hw (p : Path) (hp : p ∈ U) :
        ∃ ε > 0, ∀ x, @dist Path m.toDist x p < ε → x ∈ U := by
      let : MetricSpace Path := m
      exact (Metric.isOpen_iff.mp hU p hp).imp (fun _ h => ⟨h.1,fun _ hx => h.2 hx⟩)
    let : MetricSpace Path := slopeMetric
    apply Metric.isOpen_iff.mpr
    intro p hp
    obtain ⟨ε,hε,hWeak⟩ := hw p hp
    obtain ⟨δ,hδ,hClose⟩ := literal_close_of_strong_close ε hε
    refine ⟨δ,hδ,fun x hx => hWeak x ?_⟩
    have hStrong : strongDistance x p < δ := (slopeMetric_dist x p) ▸ hx
    have h := hClose x p hStrong
    rw [← hED] at h
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp h
  · apply TopologicalSpace.le_def.mpr
    intro U hU
    have hs (p : Path) (hp : p ∈ U) :
        ∃ ε > 0, ∀ x, strongDistance x p < ε → x ∈ U := by
      let : MetricSpace Path := slopeMetric
      obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hU p hp
      refine ⟨ε,hε,fun x hx => hBall ?_⟩
      change @dist Path slopeMetric.toDist x p < ε
      rwa [slopeMetric_dist]
    let : MetricSpace Path := m
    apply Metric.isOpen_iff.mpr
    intro p hp
    obtain ⟨ε,hε,hStrong⟩ := hs p hp
    obtain ⟨δ,hδ,hClose⟩ := strong_close_of_literal_close p ε hε
    refine ⟨δ,hδ,fun x hx => hStrong x (hClose x ?_)⟩
    rw [← hED]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hx

theorem classical_j1_completelyMetrizable : TopologicalSpace.IsCompletelyMetrizableSpace Path :=
  ⟨⟨slopeMetric,slopeMetric_topology,slopeMetric_complete⟩⟩

end WP.Probability.SpineClassical
