import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenMinimality

/-! Regular levels yield smooth, nested Dirichlet subdomains on the same
quotient. No regularity of the original outer boundary is assumed. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "Q₁" => OrbitSurface Γ
local notation "π₁" => OrbitSurface.projection Γ

omit [IsCancelSMul Γ ℍ] in
theorem regular_green_level_selection (o : Q₁) (U : ℕ → Set Q₁) (u : ℕ → Q₁ → ℝ)
    (hU : ∀ n, IsOpen (U n))
    (hu : ∀ n (z : ℍ), π₁ z ∈ U n \ {o} → HarmonicAt (realComplexLift Γ (u n)) (z : ℂ)) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n ∧ GreenRegularLevel Γ (U n) o (u n) (t n)) ∧
      (∀ n, t (n+1) < t n) ∧ Tendsto t atTop (𝓝 0) := by
  let s := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : s (n+1) < s n := by
    unfold s
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have ha (n : ℕ) : ∃ t ∈ Ioo (s (n+1)) (s n), GreenRegularLevel Γ (U n) o (u n) t := by
    by_contra! hn
    apply (isOpen_Ioo.measure_ne_zero (volume : Measure ℝ) (nonempty_Ioo.mpr (hd n)))
    exact measure_mono_null (fun x h => hn x h)
      (ae_iff.mp (actual_green_ae_regular_level Γ (U n) (hU n) o (u n) (hu n)))
  choose t ht hr using ha
  have hp (n : ℕ) : 0 < t n := lt_trans (by dsimp [s]; positivity) (ht n).1
  exact ⟨t, fun n => ⟨hp n, hr n⟩, fun n => (ht (n+1)).2.trans (ht n).1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hp n).le) (fun n => (ht n).2.le)⟩

/-- Truncation by the regular value fixes the zero boundary and preserves
the logarithmic coefficient in physical coordinates. -/
theorem regular_green_subdomain (U : Set Q₁) (hU : IsOpen U) (hC : IsConnected U)
    (hK : IsCompact (closure U)) (o : Q₁) (ho : o ∈ U)
    (u : Q₁ → ℝ) (hc : ContinuousOn u (closure U \ {o}))
    (hb : ∀ q ∈ frontier U, u q = 0) (hp : Tendsto u (𝓝[≠] o) atTop)
    (hu : ∀ z : ℍ, π₁ z ∈ U \ {o} → HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hn : ∃ M, ∀ᶠ q in 𝓝[≠] o, |u q - actualGreenLogPole Γ o q| ≤ M)
    (t : ℝ) (ht : 0 < t) (hr : GreenRegularLevel Γ U o u t) :
    let D := positiveGreenSuperlevel U o u t
    let w : Q₁ → ℝ := fun q => max (u q - t) 0
    (IsOpen D ∧ IsConnected D ∧ IsCompact (closure D) ∧ o ∈ D ∧ HasNativeSmoothBoundary Γ D) ∧
      (∀ q ∈ closure D, q ∈ U ∧ (q = o ∨ t ≤ u q)) ∧
      ContinuousOn w (closure D \ {o}) ∧ (∀ q ∈ frontier D, w q = 0) ∧
      (∀ z : ℍ, π₁ z ∈ D \ {o} → HarmonicAt (realComplexLift Γ w) (z : ℂ)) ∧
      ∃ M, ∀ᶠ q in 𝓝[≠] o, |w q - actualGreenLogPole Γ o q| ≤ M := by
  intro D w
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hC.isPreconnected
  obtain ⟨hd, hs⟩ := positive_green_superlevel_open_and_closure U hU o ho u hc hb hp t ht
  have hf := actual_green_regular_level_eq_frontier Γ U hU o ho u hc hb hp t ht hr
  have hD : IsConnected D :=
    actual_green_positive_superlevel_connected Γ U hU hK o ho u hc hb hp hu t ht
  have hs' : closure D ⊆ closure U := hs.trans subset_closure
  refine ⟨⟨hd, hD, hK.of_isClosed_subset isClosed_closure hs', ⟨ho, Or.inl rfl⟩,
    actual_green_regular_superlevel_has_smooth_boundary Γ U hU o ho u hc hb hp hu t ht hr⟩,
    ?_, ((hc.mono (sdiff_subset_sdiff hs' Subset.rfl)).sub continuousOn_const).sup
      continuousOn_const, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨hs hq, ?_⟩
    by_cases h : q ∈ D
    · exact h.2.imp_right le_of_lt
    · have hq' : q ∈ frontier D := by rw [hd.frontier_eq]; exact ⟨hq, h⟩
      rw [hf] at hq'
      exact Or.inr hq'.2.ge
  · intro q hq
    rw [hf] at hq
    dsimp [w]
    rw [hq.2, sub_self, max_self]
  · intro z hz
    have he : realComplexLift Γ w =ᶠ[𝓝 (z : ℂ)]
        (realComplexLift Γ u - fun _ => t) := by
      rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
      filter_upwards [(OrbitSurface.continuous_projection Γ).continuousAt.eventually
        ((hd.sdiff isClosed_singleton).mem_nhds hz)] with y hy
      simp only [Pi.sub_apply, realComplexLift_projection]
      exact max_eq_left (sub_nonneg.mpr (hy.1.2.resolve_left hy.2).le)
    exact (harmonicAt_congr_nhds he).2
      ((hu z ⟨hz.1.1, hz.2⟩).sub (harmonicAt_const t))
  · obtain ⟨M,hM⟩ := hn
    refine ⟨M + |t|, ?_⟩
    filter_upwards [hp.eventually_gt_atTop t, hM] with q hq hq'
    rw [show w q = u q - t from max_eq_left (sub_nonneg.mpr hq.le),
      sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add_left hq' _)
end WP.V5.Local.ConformalWitness.AnchoredHull
