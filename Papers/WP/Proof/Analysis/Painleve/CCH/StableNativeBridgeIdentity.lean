import Papers.WP.Proof.Analysis.Painleve.CCH.StableNativeBridgeGeometry

/-! Analytic uniqueness from the actual real tail, followed by continuity
inside the closed wedge at the original selected anti-Stokes boundary. -/
noncomputable section
namespace WP.Analysis.PainleveCCHActual
open Set Filter Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel WP.Analysis.PainleveSectorStable
open scoped Topology BoundedContinuousFunction

lemma bridgeDomain_eq_of_real_tail (s : Side) {B : ℝ} (hB : 0 < B)
    (h g : ℂ → ℂ) (ha : AnalyticOnNhd ℂ h (bridgeDomain s B))
    (ga : AnalyticOnNhd ℂ g (bridgeDomain s B))
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t → h (t : ℂ) = g (t : ℂ)) :
    EqOn h g (bridgeDomain s B) := by
  let a := max B K + 1
  have haB : B < a := by dsimp [a]; linarith [le_max_left B K]
  have haK : K < a := by dsimp [a]; linarith [le_max_right B K]
  have hmem := positiveReal_mem_bridgeDomain s hB haB
  apply ha.eqOn_of_preconnected_of_mem_closure ga (bridgeDomain_preconnected s hB) hmem
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨((a + ε / 2 : ℝ) : ℂ), ?_, ?_⟩
  · constructor
    · exact heq _ (by linarith)
    · simp only [mem_singleton_iff, Complex.ofReal_inj]
      linarith
  · rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith :
      0 ≤ a + ε / 2 - a)]
    linarith

lemma selected_boundary_eq_of_bridge (s : Side) {R B H : ℝ}
    (hR : 0 < R) (_hB : 0 < B) (hRB : R ≤ B) (hHB : H ≤ B)
    (h g : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ h (nativeDomain s (Real.pi / 8) H))
    (gc : ContinuousOn g (stableWedge s R))
    (heq : EqOn h g (bridgeDomain s B)) {t : ℝ} (ht : B < t) :
    h (ray (sideSign s * Real.pi / 2) t) = g (ray (sideSign s * Real.pi / 2) t) := by
  let z := ray (sideSign s * Real.pi / 2) t
  let u : ℝ → ℂ := fun ε => (ε : ℂ) + z
  have hzQ : z ∈ stableWedge s R :=
    selectedRay_mem_stableWedge s hR (hRB.trans ht.le)
  have hzN : z ∈ nativeDomain s (Real.pi / 8) H :=
    selected_mem_nativeDomain s (hHB.trans_lt ht)
  have hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have hc : Continuous u := Complex.continuous_ofReal.add continuous_const
    have h : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) :=
      (hc.tendsto 0).mono_left inf_le_left
    simpa only [u, Complex.ofReal_zero, zero_add] using h
  have huQ : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝[stableWedge s R] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hu, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp [u]
    rw [add_comm]
    exact stableWedge_horizontal hzQ (le_of_lt hε)
  have hhlim := (ha z hzN).continuousAt.tendsto.comp hu
  have hglim := (gc z hzQ).tendsto.comp huQ
  have hevent : (fun ε : ℝ => h (u ε)) =ᶠ[𝓝[>] (0 : ℝ)] fun ε => g (u ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact heq (selected_positive_shift_mem_bridgeDomain s ht hε)
  exact tendsto_nhds_unique (hhlim.congr' hevent) hglim

lemma native_eq_selected_tail_of_real_tail (s : Side) {R H : ℝ}
    (hR : 0 < R) (_hH : 0 < H) (h g : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ h (nativeDomain s (Real.pi / 8) H))
    (ga : AnalyticOnNhd ℂ g (stableInterior s R))
    (gc : ContinuousOn g (stableWedge s R))
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t → h (t : ℂ) = g (t : ℂ)) :
    ∀ t : ℝ, max R H < t →
      h (ray (sideSign s * Real.pi / 2) t) = g (ray (sideSign s * Real.pi / 2) t) := by
  let B := max R H
  have hB : 0 < B := lt_max_of_lt_left hR
  have hu := bridgeDomain_subset_interior s hB (le_max_left R H)
  have hn := bridgeDomain_subset_nativeDomain s hB (le_max_right R H)
  have hb := bridgeDomain_eq_of_real_tail s hB h g (ha.mono hn) (ga.mono hu) K heq
  intro t ht
  exact selected_boundary_eq_of_bridge s hR hB (le_max_left R H) (le_max_right R H)
    h g ha gc hb ht

end WP.Analysis.PainleveCCHActual
