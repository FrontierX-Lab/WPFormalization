import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenSuperlevel
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitAwayPole
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitUnitSource

/-! On the original quotient, a shared normalized logarithmic pole gives
the Dirichlet comparison and hence minimality of the increasing Green limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem actual_punctured_weak_maximum
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsConnected U)
    (hUC : IsCompact (closure U)) (o : OrbitSurface Γ) (ho : o ∈ U)
    (f : OrbitSurface Γ → ℝ) (hCont : ContinuousOn f (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, f q ≤ 0) (hNear : ∀ᶠ q in 𝓝[≠] o, f q ≤ 0)
    (hH : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ f) (z : ℂ)) :
    ∀ q ∈ U \ {o}, f q ≤ 0 := by
  intro q hq
  by_contra! hPositive
  let O := U \ {o}
  let D := {p ∈ O | 0 < f p}
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hD : IsOpen D :=
    (hCont.mono (sdiff_subset_sdiff_left subset_closure)).isOpen_inter_preimage hO isOpen_Ioi
  have hDQ : q ∈ D := ⟨hq,hPositive⟩
  have hClSub : closure D ⊆ closure U := closure_mono fun _ hp => hp.1.1
  have hOcl : o ∉ closure D := by
    rw [eventually_nhdsWithin_iff] at hNear
    intro h
    obtain ⟨p,hp,hpD⟩ := mem_closure_iff_nhds.mp h _ hNear
    exact hpD.2.not_ge (hp hpD.1.2)
  have hC : IsCompact (closure D) := hUC.of_isClosed_subset isClosed_closure hClSub
  have hCC : ContinuousOn f (closure D) :=
    hCont.mono fun p hp => ⟨hClSub hp,fun he => hOcl (he ▸ hp)⟩
  obtain ⟨p,hp,hMax⟩ := hC.exists_isMaxOn ⟨q,subset_closure hDQ⟩ hCC
  have hp0 : 0 < f p := hPositive.trans_le (hMax (subset_closure hDQ))
  let M := closure D ∩ f ⁻¹' {f p}
  have hpM : p ∈ M := ⟨hp,rfl⟩
  have hMC : IsClosed M :=
    hCC.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hMD : M ⊆ D := by
    intro w hw
    have he : f w = f p := hw.2
    have hwo : w ≠ o := fun h => hOcl (h ▸ hw.1)
    have hwU : w ∈ U := by
      by_contra hn
      have hwF : w ∈ frontier U := hU.frontier_eq.symm ▸ ⟨hClSub hw.1,hn⟩
      exact hp0.not_ge (he ▸ hBoundary w hwF)
    exact ⟨⟨hwU,hwo⟩,he.symm ▸ hp0⟩
  have hMO : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    let hW := hMD hw
    have he : f w = f p := hw.2
    have hLoc : IsLocalMax f w := by
      filter_upwards [hD.mem_nhds hW] with r hr
      exact (hMax (subset_closure hr)).trans_eq he.symm
    have hCnst : ∀ᶠ r in 𝓝 w, f r = f w := by
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ w
      exact quotient_harmonic_locally_constant_at_max Γ f z (hH z hW.1) hLoc
    filter_upwards [hD.mem_nhds hW,hCnst] with r hr hr'
    exact ⟨subset_closure hr,hr'.trans he⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConn.isPreconnected
  have hCl : IsClopen (Subtype.val ⁻¹' M : Set U) :=
    ⟨hMC.preimage continuous_subtype_val,hMO.preimage continuous_subtype_val⟩
  have hAll := hCl.eq_univ ⟨⟨p,(hMD hpM).1.1⟩,hpM⟩
  have hoM : o ∈ M := by
    change (⟨o,ho⟩ : U) ∈ Subtype.val ⁻¹' M
    rw [hAll]
    trivial
  exact hOcl hoM.1

/-- The actual Dirichlet comparison on a bounded domain, for harmonic
fields with the same normalized pole up to a bounded local difference. -/
theorem actual_dirichlet_green_compare_of_bounded_pole_difference
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsConnected U)
    (hUC : IsCompact (closure U)) (o : OrbitSurface Γ) (ho : o ∈ U)
    (f g : OrbitSurface Γ → ℝ)
    (hfC : ContinuousOn f (closure U \ {o})) (hgC : ContinuousOn g (closure U \ {o}))
    (hfH : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ f) (z : ℂ))
    (hgH : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ g) (z : ℂ))
    (hFront : ∀ q ∈ frontier U, f q ≤ g q ∧ 0 ≤ g q)
    (hPole : Tendsto g (𝓝[≠] o) atTop)
    (hBound : ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] o, f q - g q ≤ C) :
    ∀ q ∈ U \ {o}, f q ≤ g q := by
  intro q hq
  by_contra! hBad
  obtain ⟨ε,hε,hGap⟩ := exists_pos_mul_lt (sub_pos.mpr hBad) (g q)
  let w (p : OrbitSurface Γ) := f p - g p - ε * g p
  have hW : ContinuousOn w (closure U \ {o}) :=
    (hfC.sub hgC).sub (continuousOn_const.mul hgC)
  have hWFront (p : OrbitSurface Γ) (hp : p ∈ frontier U) : w p ≤ 0 := by
    dsimp [w]
    exact sub_nonpos.mpr ((sub_nonpos.mpr (hFront p hp).1).trans (mul_nonneg hε.le (hFront p hp).2))
  obtain ⟨C,hC⟩ := hBound
  have hNear : ∀ᶠ p in 𝓝[≠] o, w p ≤ 0 := by
    filter_upwards [hC,hPole.eventually_gt_atTop (C / ε)] with p hp1 hp2
    rw [div_lt_iff₀ hε,mul_comm] at hp2
    dsimp [w]
    linarith only [hp1,hp2]
  have hWH (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U \ {o}) :
      HarmonicAt (realComplexLift Γ w) (z : ℂ) := by
    have hh := ((hfH z hz).sub (hgH z hz)).sub ((hgH z hz).const_smul (c := ε))
    apply (harmonicAt_congr_nhds ?_).mp hh
    change ∀ᶠ y : ℂ in 𝓝 (z : ℂ),
      ((realComplexLift Γ f - realComplexLift Γ g) - ε • realComplexLift Γ g) y =
        realComplexLift Γ w y
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,Filter.eventually_map]
    exact Eventually.of_forall fun y => by
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,realComplexLift_projection,w]
  have hResult := actual_punctured_weak_maximum Γ U hU hConn hUC o ho w hW hWFront hNear hWH q hq
  dsimp [w] at hResult
  rw [mul_comm] at hGap
  linarith only [hResult,hGap]

/-- The positive logarithmic singularity in the original hyperbolic
metric, with the fundamental coefficient for the positive Laplacian. -/
def actualGreenLogPole (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o q : OrbitSurface Γ) : ℝ :=
  -(2 * Real.pi)⁻¹ * Real.log (dist q o)

theorem actualGreenLogPole_tendsto
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) : Tendsto (actualGreenLogPole Γ o) (𝓝[≠] o) atTop := by
  let d (q : OrbitSurface Γ) := dist q o
  have hD : ContinuousAt d o := continuous_id.continuousAt.dist continuousAt_const
  have hd : Tendsto d (𝓝[≠] o) (𝓝 0) := by
    have h : Tendsto d (𝓝[≠] o) (𝓝 (dist o o)) := hD.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [dist_self] using h
  have hdP : ∀ᶠ q in 𝓝[≠] o, d q ∈ Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact dist_pos.mpr hq
  have hLog := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hd,hdP⟩)
  let c := (2 * Real.pi)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  apply Filter.tendsto_atTop.mpr
  intro B
  filter_upwards [hLog.eventually_lt_atBot (-(B/c))] with q hq
  change B ≤ -c * Real.log (d q)
  change Real.log (d q) < -(B/c) at hq
  have hC := mul_lt_mul_of_pos_left hq hc
  rw [mul_neg,mul_div_cancel₀ _ hc.ne'] at hC
  rw [neg_mul]
  linarith only [hC]

private theorem green_normalized_pole_difference
    {Q : Type*} [TopologicalSpace Q] (o : Q) (u v σ : Q → ℝ)
    (hu : ∃ A : ℝ, ∀ᶠ q in 𝓝[≠] o, |u q - σ q| ≤ A)
    (hv : ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |v q - σ q| ≤ B) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] o, u q - v q ≤ C := by
  obtain ⟨A,hA⟩ := hu
  obtain ⟨B,hB⟩ := hv
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with q hqA hqB
  linarith only [(le_abs_self _).trans hqA,(neg_le_neg hqB).trans (neg_abs_le _)]

/-- A bounded remainder at the original normalized logarithmic
singularity gives the divergent pole. -/
theorem actual_green_field_tendsto_of_normalized_pole
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (v : OrbitSurface Γ → ℝ)
    (hv : ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |v q - actualGreenLogPole Γ o q| ≤ B) :
    Tendsto v (𝓝[≠] o) atTop := by
  obtain ⟨B,hB⟩ := hv
  apply Filter.tendsto_atTop.mpr
  intro M
  filter_upwards [(actualGreenLogPole_tendsto Γ o).eventually_gt_atTop (M+B),hB] with q hq hqB
  linarith only [hq,(neg_le_neg hqB).trans (neg_abs_le (v q - actualGreenLogPole Γ o q))]

/-- A Dirichlet kernel with the normalized positive pole is strictly
positive at every other point of its original connected domain. -/
theorem actual_dirichlet_green_pos
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsConnected U)
    (hUC : IsCompact (closure U)) (o : OrbitSurface Γ) (ho : o ∈ U)
    (u : OrbitSurface Γ → ℝ) (hC : ContinuousOn u (closure U \ {o}))
    (hB : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hH : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) :
    ∀ q ∈ U \ {o}, 0 < u q := by
  let v := fun p => -u p
  have hV (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U \ {o}) :
      HarmonicAt (realComplexLift Γ v) (z : ℂ) := by
    have heq : -(realComplexLift Γ u) =ᶠ[𝓝 (z : ℂ)] realComplexLift Γ v := by
      change ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (-realComplexLift Γ u) w = realComplexLift Γ v w
      rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, Filter.eventually_map]
      exact Eventually.of_forall fun w => by
        rw [Pi.neg_apply, realComplexLift_projection, realComplexLift_projection]
    exact (harmonicAt_congr_nhds heq).mp (hH z hz).neg
  have hNear := hPole.eventually_gt_atTop (0 : ℝ)
  have hNonpos := actual_punctured_weak_maximum Γ U hU hConn hUC o ho v hC.neg
    (fun p hp => by dsimp [v]; rw [hB p hp, neg_zero])
    (hNear.mono fun _ hp => neg_nonpos.mpr hp.le) hV
  have hPunctured : IsOpen (U \ {o}) := hU.sdiff isClosed_singleton
  let Z : Set U := {p | p.val ≠ o ∧ u p.val = 0}
  have hZopen : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hpD : p.val ∈ U \ {o} := ⟨p.property,hp.1⟩
    have hMax : IsLocalMax v p.val := by
      filter_upwards [hPunctured.mem_nhds hpD] with r hr
      simpa [v,hp.2] using hNonpos r hr
    have hConst : ∀ᶠ r in 𝓝 p.val, v r = v p.val := by
      obtain ⟨z,hz⟩ := OrbitSurface.projection_surjective Γ p.val
      rw [← hz] at hpD hMax ⊢
      exact quotient_harmonic_locally_constant_at_max Γ v z (hV z hpD) hMax
    have hEv : ∀ᶠ r in 𝓝 p.val, r ≠ o ∧ u r = 0 := by
      filter_upwards [hPunctured.mem_nhds hpD,hConst] with r hr he
      exact ⟨hr.2,by simpa [v,hp.2] using he⟩
    exact (continuous_subtype_val.continuousAt (x := p)).eventually hEv
  have hZclosed : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hEv : ∀ᶠ r in 𝓝 p.val, ¬ (r ≠ o ∧ u r = 0) := by
      by_cases he : p.val = o
      · rw [he]
        rw [eventually_nhdsWithin_iff] at hNear
        filter_upwards [hNear] with r hr h
        exact (hr h.1).ne' h.2
      · have hpD : p.val ∈ U \ {o} := ⟨p.property,he⟩
        have hCont := ((hC.mono (sdiff_subset_sdiff_left subset_closure)) p.val hpD).continuousAt
          (hPunctured.mem_nhds hpD)
        have hp0 : u p.val ≠ 0 := fun h => hp ⟨he,h⟩
        have hNonzero : ∀ᶠ r in 𝓝 p.val, u r ∈ ({0}ᶜ : Set ℝ) :=
          hCont (isClosed_singleton.isOpen_compl.mem_nhds hp0)
        filter_upwards [hNonzero] with r hr h
        exact hr h.2
    exact (continuous_subtype_val.continuousAt (x := p)).eventually hEv
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConn.isPreconnected
  intro q hq
  apply lt_of_le_of_ne (neg_nonpos.mp (hNonpos q hq))
  intro hq0
  have hAll := (show IsClopen Z from ⟨hZclosed,hZopen⟩).eq_univ ⟨⟨q,hq.1⟩,hq.2,hq0.symm⟩
  have hoZ : (⟨o,ho⟩ : U) ∈ Z := hAll.symm ▸ mem_univ _
  exact hoZ.1 rfl

/-- Normalized Dirichlet kernels chosen on strictly nested original
domains have nonnegative values, the prescribed positive pole and
pointwise monotonicity after zero extension. -/
theorem actual_normalized_dirichlet_green_family_monotone
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (U : ℕ → Set (OrbitSurface Γ))
    (hU : ∀ n, IsOpen (U n)) (hConn : ∀ n, IsConnected (U n))
    (hCompact : ∀ n, IsCompact (closure (U n))) (ho : ∀ n, o ∈ U n)
    (hNest : ∀ n, closure (U n) ⊆ U (n + 1))
    (u : ℕ → OrbitSurface Γ → ℝ) (hValue : ∀ n, u n o = 0)
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hNorm : ∀ n, ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |u n q - actualGreenLogPole Γ o q| ≤ B) :
    (∀ n, Tendsto (u n) (𝓝[≠] o) atTop) ∧
      (∀ n q, q ∈ U n \ {o} → 0 ≤ u n q) ∧
      ∀ q, Monotone (fun n => u n q) := by
  have hPole (n : ℕ) : Tendsto (u n) (𝓝[≠] o) atTop :=
    actual_green_field_tendsto_of_normalized_pole Γ o (u n) (hNorm n)
  have hPos (n : ℕ) (q : OrbitSurface Γ) (hq : q ∈ U n \ {o}) : 0 ≤ u n q := by
    let v := fun p => -u n p
    have hV : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U n \ {o} →
        HarmonicAt (realComplexLift Γ v) (z : ℂ) := by
      intro z hz
      have heq : -(realComplexLift Γ (u n)) =ᶠ[𝓝 (z : ℂ)] realComplexLift Γ v := by
        change ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (-realComplexLift Γ (u n)) w = realComplexLift Γ v w
        rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, Filter.eventually_map]
        exact Eventually.of_forall fun w => by
          rw [Pi.neg_apply, realComplexLift_projection, realComplexLift_projection]
      exact (harmonicAt_congr_nhds heq).mp (hHarmonic n z hz).neg
    exact neg_nonpos.mp (actual_punctured_weak_maximum Γ (U n) (hU n) (hConn n)
      (hCompact n) o (ho n) v (hCont n).neg
      (fun p hp => by dsimp [v]; rw [hBoundary n p hp, neg_zero])
      ((hPole n).eventually_gt_atTop 0 |>.mono (fun _ hp => neg_nonpos.mpr hp.le))
      hV q hq)
  refine ⟨hPole, hPos, ?_⟩
  have hUMono : Monotone U := monotone_nat_of_le_succ fun n => subset_closure.trans (hNest n)
  intro q n m hnm
  change u n q ≤ u m q
  rcases lt_or_eq_of_le hnm with hlt | rfl
  · have hSub : closure (U n) ⊆ U m := (hNest n).trans (hUMono (Nat.succ_le_of_lt hlt))
    by_cases hqo : q = o
    · subst q
      simp only [hValue n, hValue m, le_refl]
    by_cases hqn : q ∈ U n
    · refine actual_dirichlet_green_compare_of_bounded_pole_difference Γ (U n) (hU n)
        (hConn n) (hCompact n) o (ho n) (u n) (u m) (hCont n)
        ((hCont m).mono (sdiff_subset_sdiff_left (hSub.trans subset_closure)))
        (hHarmonic n) (fun z hz => hHarmonic m z ⟨hSub (subset_closure hz.1),hz.2⟩)
        ?_ (hPole m)
        (green_normalized_pole_difference o (u n) (u m) (actualGreenLogPole Γ o) (hNorm n) (hNorm m))
        q ⟨hqn,hqo⟩
      intro p hp
      have hpo : p ≠ o := by
        intro he
        rw [(hU n).frontier_eq] at hp
        exact hp.2 (he.symm ▸ ho n)
      have hpM : 0 ≤ u m p := hPos m p ⟨hSub (frontier_subset_closure hp), hpo⟩
      exact ⟨(hBoundary n p hp).trans_le hpM,hpM⟩
    · rw [hExt n q hqn]
      by_cases hqm : q ∈ U m
      · exact hPos m q ⟨hqm,hqo⟩
      · rw [hExt m q hqm]
  · exact le_rfl

/-- On the original surface the increasing Green limit is at most every
nonnegative harmonic kernel with the same local logarithmic normalization. -/
theorem actual_green_exhaustion_minimal_of_normalized_poles
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hConn : ∀ n, IsConnected (U n)) (hCompact : ∀ n, IsCompact (closure (U n)))
    (ho : ∀ n, o ∈ U n) (u : ℕ → OrbitSurface Γ → ℝ)
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hNorm : ∀ n, ∃ A : ℝ, ∀ᶠ q in 𝓝[≠] o, |u n q - actualGreenLogPole Γ o q| ≤ A)
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q)))
    (v : OrbitSurface Γ → ℝ) (hv : ∀ q ≠ o, 0 ≤ v q)
    (hvH : ∀ z : ℍ, OrbitSurface.projection Γ z ≠ o → HarmonicAt (realComplexLift Γ v) (z : ℂ))
    (hvLog : ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |v q - actualGreenLogPole Γ o q| ≤ B) :
    ∀ q ≠ o, (⨆ n, u n q) ≤ v q := by
  intro q hq
  apply le_of_tendsto (hLimit q hq)
  exact Eventually.of_forall fun n => by
    by_cases hqu : q ∈ U n
    · apply actual_dirichlet_green_compare_of_bounded_pole_difference Γ (U n) (hU n)
        (hConn n) (hCompact n) o (ho n) (u n) v (hCont n)
        ((actual_green_harmonic_field_continuous_away_pole Γ o v hvH).mono (fun _ hp => hp.2))
        (hHarmonic n) (fun z hz => hvH z hz.2) _ (actual_green_field_tendsto_of_normalized_pole Γ o v hvLog)
        (green_normalized_pole_difference o (u n) v (actualGreenLogPole Γ o) (hNorm n) hvLog)
        q ⟨hqu,hq⟩
      intro p hp
      have he : p ≠ o := fun e => (disjoint_interior_frontier : Disjoint (interior (U n)) (frontier (U n))).le_bot
        ⟨(hU n).interior_eq.symm ▸ (e.symm ▸ ho n),hp⟩
      exact ⟨(hBoundary n p hp).trans_le (hv p he),hv p he⟩
    · exact (hExt n q hqu).trans_le (hv q hq)

/-- A finite monotone original Green limit keeps the actual local
logarithmic singularity of the source family. Uniform exterior bounds
give one bound on the remainder across the entire family. -/
theorem actual_green_exhaustion_limit_has_normalized_log_pole
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (U : ℕ → Set (OrbitSurface Γ))
    (hU : ∀ n, IsOpen (U n)) (hConn : ∀ n, IsConnected (U n))
    (hCompact : ∀ n, IsCompact (closure (U n))) (ho : ∀ n, o ∈ U n)
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (hNorm : ∀ n, ∃ A : ℝ, ∀ᶠ q in 𝓝[≠] o, |u n q - actualGreenLogPole Γ o q| ≤ A)
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q))) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝[≠] o,
      |(⨆ n, u n q) - actualGreenLogPole Γ o q| ≤ C := by
  let σ := actualGreenLogPole Γ o
  have hPole (n : ℕ) : Tendsto (u n) (𝓝[≠] o) atTop :=
    actual_green_field_tendsto_of_normalized_pole Γ o (u n) (hNorm n)
  let D := positiveGreenSuperlevel (U 0) o (u 0) 1
  have hoD : o ∈ D := ⟨ho 0,Or.inl rfl⟩
  obtain ⟨hD,hDU⟩ := positive_green_superlevel_open_and_closure (U 0) (hU 0) o (ho 0)
    (u 0) (hCont 0) (hBoundary 0) (hPole 0) 1 zero_lt_one
  let : PreconnectedSpace (U 0) := isPreconnected_iff_preconnectedSpace.mp (hConn 0).isPreconnected
  have hDC := actual_green_positive_superlevel_connected Γ (U 0) (hU 0) (hCompact 0) o (ho 0)
    (u 0) (hCont 0) (hBoundary 0) (hPole 0) (hHarmonic 0) 1 zero_lt_one
  have hDCompact : IsCompact (closure D) :=
    (hCompact 0).of_isClosed_subset isClosed_closure (hDU.trans subset_closure)
  obtain ⟨r,hr,hrD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hoD)
  let K := closedBall o (r/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKo : o ∈ interior K := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (half_pos hr))
  have hKD : K ⊆ D := (closedBall_subset_ball (half_lt_self hr)).trans hrD
  have hHL := actual_green_exhaustion_limit_harmonic Γ o U hU hUMono hCover u hMono hHarmonic hLimit
  obtain ⟨M,hM,hBound⟩ := actual_green_exhaustion_bounded_outside_compact Γ o U hU hConn hCompact ho
    u hMono hExt hCont hBoundary hPole hHarmonic hLimit hHL K hK hKo
  let v (q : OrbitSurface Γ) := u 0 q + M
  have hVLog : ∃ A : ℝ, ∀ᶠ q in 𝓝[≠] o, |v q - σ q| ≤ A := by
    obtain ⟨A, hA⟩ := hNorm 0
    refine ⟨A+M,?_⟩
    filter_upwards [hA] with q hq
    rw [show v q - σ q = (u 0 q - σ q) + M by dsimp [v]; ring]
    exact (abs_add_le _ _).trans (add_le_add hq (abs_of_pos hM).le)
  have hVh (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ D \ {o}) :
      HarmonicAt (realComplexLift Γ v) (z : ℂ) := by
    have h := (hHarmonic 0 z ⟨hz.1.1,hz.2⟩).add (harmonicAt_const M)
    apply (harmonicAt_congr_nhds ?_).mp h
    change ∀ᶠ w : ℂ in 𝓝 (z : ℂ),
      realComplexLift Γ (u 0) w + M = realComplexLift Γ v w
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,Filter.eventually_map]
    exact Eventually.of_forall fun w => by simp only [realComplexLift_projection,v]
  have hLe (n : ℕ) (q : OrbitSurface Γ) (hq : q ∈ D \ {o}) : u n q ≤ v q := by
    have hSub : closure D \ {o} ⊆ closure (U n) \ {o} :=
      sdiff_subset_sdiff_left (hDU.trans ((hUMono (Nat.zero_le n)).trans subset_closure))
    apply actual_dirichlet_green_compare_of_bounded_pole_difference Γ D hD hDC hDCompact o hoD
      (u n) v ((hCont n).mono hSub)
      (((hCont 0).mono (sdiff_subset_sdiff_left (hDU.trans subset_closure))).add continuousOn_const)
      (fun z hz => hHarmonic n z ⟨hUMono (Nat.zero_le n) hz.1.1,hz.2⟩) hVh _
      (actual_green_field_tendsto_of_normalized_pole Γ o v hVLog)
      (green_normalized_pole_difference o (u n) v σ (hNorm n) hVLog) q hq
    intro p hp
    have hpD : p ∉ D := ((hD.frontier_eq) ▸ hp).2
    have hpo : p ≠ o := fun he => hpD (he.symm ▸ hoD)
    have hpu : p ∈ U 0 \ {o} := ⟨hDU (frontier_subset_closure hp),hpo⟩
    have hpK : p ∉ K := fun hp' => hpD (hKD hp')
    have h0 := hPos 0 p hpu
    exact ⟨(hBound n p hpK).trans (by dsimp [v]; linarith only [h0]),
      add_nonneg h0 hM.le⟩
  obtain ⟨B,hB⟩ := hNorm 0
  refine ⟨B + M,?_⟩
  filter_upwards [nhdsWithin_le_nhds (hD.mem_nhds hoD),self_mem_nhdsWithin,hB] with q hq hqo hqB
  have hUp : (⨆ n, u n q) ≤ v q :=
    le_of_tendsto (hLimit q hqo) (Eventually.of_forall fun n => hLe n q ⟨hq,hqo⟩)
  have hDown : u 0 q ≤ (⨆ n, u n q) :=
    ge_of_tendsto (hLimit q hqo) (Eventually.of_forall fun n => hMono q (Nat.zero_le n))
  dsimp [v] at hUp
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hqB).1,hDown,hM],
    by linarith only [(abs_le.mp hqB).2,hUp]⟩

/-- The finite-density anchored Green argument gives the actual normalized
minimal positive Green kernel. The finite Dirichlet sources, including
their classical local logarithmic normalization, are all on this quotient. -/
theorem actual_normalized_minimal_green_of_anchored_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hArea : OrbitSurface.area Γ univ = ⊤) (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hConn : ∀ n, IsConnected (U n)) (hCompact : ∀ n, IsCompact (closure (U n)))
    (ho : ∀ n, o ∈ U n) (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hUnit : ∀ n, HasGreenUnitSource Γ (U n) o (u n) (hHarmonic n))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (hNorm : ∀ n, ∃ A : ℝ, ∀ᶠ q in 𝓝[≠] o, |u n q - actualGreenLogPole Γ o q| ≤ A)
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface Γ), IsOpen D → IsConnected D → IsCompact (closure D) → o ∈ D →
      HasNativeSmoothBoundary Γ D → V ≤ (OrbitSurface.area Γ D).toReal →
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    let L (q : OrbitSurface Γ) := ⨆ n, u n q
    (∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (L q)) ∧ 0 < L q) ∧
      (∃ hH : ∀ z : ℍ, OrbitSurface.projection Γ z ≠ o →
        HarmonicAt (realComplexLift Γ L) (z : ℂ),
        HasGreenUnitSource Γ univ o L (fun z hz => hH z hz.2)) ∧
      (∃ C : ℝ, ∀ᶠ q in 𝓝[≠] o, |L q - actualGreenLogPole Γ o q| ≤ C) ∧
      ∀ v : OrbitSurface Γ → ℝ, (∀ q ≠ o, 0 ≤ v q) →
        (∀ z : ℍ, OrbitSurface.projection Γ z ≠ o → HarmonicAt (realComplexLift Γ v) (z : ℂ)) →
        (∃ A : ℝ, ∀ᶠ q in 𝓝[≠] o, |v q - actualGreenLogPole Γ o q| ≤ A) →
        ∀ q ≠ o, L q ≤ v q := by
  have hP (n : ℕ) : Tendsto (u n) (𝓝[≠] o) atTop :=
    actual_green_field_tendsto_of_normalized_pole Γ o (u n) (hNorm n)
  obtain ⟨hResult,hH⟩ := actual_green_exhaustion_positive_harmonic_limit_of_unit_sources
    Γ hArea o U hU hConn hCompact ho hUMono hCover u hMono hExt hCont hBoundary hP
    hHarmonic hUnit hPos V κ hV hκ hIso
  have hLim q hq := (hResult q hq).1
  refine ⟨hResult,⟨hH,?_⟩,?_,?_⟩
  · exact actual_green_exhaustion_limit_unit_source Γ o U hU hUMono hCover
      u hMono hHarmonic hUnit hLim
  · exact actual_green_exhaustion_limit_has_normalized_log_pole Γ o U hU hConn hCompact
      ho hUMono hCover u hMono hExt hCont hBoundary hHarmonic hPos hNorm hLim
  · exact actual_green_exhaustion_minimal_of_normalized_poles Γ o U hU hConn hCompact
      ho u hExt hCont hBoundary hHarmonic hNorm hLim

/-- Two normalized Dirichlet fields on the same physical domain agree
pointwise, with the original zero extension and the same pole convention. -/
theorem actual_normalized_dirichlet_green_eq
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsConnected U)
    (hCompact : IsCompact (closure U)) (o : OrbitSurface Γ) (ho : o ∈ U)
    (u v : OrbitSurface Γ → ℝ)
    (hu0 : u o = 0) (hv0 : v o = 0)
    (huExt : ∀ q ∉ U, u q = 0) (hvExt : ∀ q ∉ U, v q = 0)
    (huC : ContinuousOn u (closure U \ {o})) (hvC : ContinuousOn v (closure U \ {o}))
    (huB : ∀ q ∈ frontier U, u q = 0) (hvB : ∀ q ∈ frontier U, v q = 0)
    (huH : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hvH : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ v) (z : ℂ))
    (huN : ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |u q - actualGreenLogPole Γ o q| ≤ B)
    (hvN : ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |v q - actualGreenLogPole Γ o q| ≤ B) :
    u = v := by
  have huv := actual_dirichlet_green_compare_of_bounded_pole_difference Γ U hU hConn hCompact
    o ho u v huC hvC huH hvH
    (fun q hq => by rw [huB q hq,hvB q hq]; exact ⟨le_rfl,le_rfl⟩)
    (actual_green_field_tendsto_of_normalized_pole Γ o v hvN)
    (green_normalized_pole_difference o u v (actualGreenLogPole Γ o) huN hvN)
  have hvu := actual_dirichlet_green_compare_of_bounded_pole_difference Γ U hU hConn hCompact
    o ho v u hvC huC hvH huH
    (fun q hq => by rw [huB q hq,hvB q hq]; exact ⟨le_rfl,le_rfl⟩)
    (actual_green_field_tendsto_of_normalized_pole Γ o u huN)
    (green_normalized_pole_difference o v u (actualGreenLogPole Γ o) hvN huN)
  funext q
  by_cases hqo : q = o
  · rw [hqo,hu0,hv0]
  by_cases hqU : q ∈ U
  · exact le_antisymm (huv q ⟨hqU,hqo⟩) (hvu q ⟨hqU,hqo⟩)
  · rw [huExt q hqU,hvExt q hqU]

end WP.V5.Local.ConformalWitness.AnchoredHull
