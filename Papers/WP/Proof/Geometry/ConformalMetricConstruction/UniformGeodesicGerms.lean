import Papers.WP.Proof.Geometry.ConformalMetricConstruction.UniformLocalGeodesicODE
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicOverlap
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveSpeed

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [CompactSpace M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem contDiffOn_ode_solution {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hF : ContDiffOn ℝ ∞ F U) {z : ℝ → ℂ × ℂ} {J : Set ℝ} (hJ : IsOpen J)
    (hU : MapsTo z J U) (hDeriv : ∀ t ∈ J, HasDerivAt z (F (z t)) t) : ContDiffOn ℝ ∞ z J := by
  apply contDiffOn_infty.2
  intro k
  have hDiff : DifferentiableOn ℝ z J := fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt
  induction k with
  | zero => exact contDiffOn_zero.mpr hDiff.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨hDiff, by simp, ?_⟩
    exact ((hF.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp ih hU).congr (fun t ht => (hDeriv t ht).deriv)

private theorem chart_ode_coordinateSpeed_constant (hw : SmoothWeight M w) (i : ℕ)
    {α : ℝ → ℂ × ℂ} {I : Set ℝ} (hI : IsOpen I) (hConn : IsPreconnected I)
    (hα : ∀ t ∈ I, (α t).1 ∈ (A.chart i).target ∧
      HasDerivAt α (chartGeodesicSpray w i (α t)) t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    coordinateSpeed w i (α s).1 (α s).2 = coordinateSpeed w i (α t).1 (α t).2 := by
  let z (t : ℝ) := (α t).1
  let v (t : ℝ) := (α t).2
  let E (t : ℝ) := w.weight i (z t) * ‖v t‖ ^ 2
  have hD (t : ℝ) (ht : t ∈ I) : HasDerivAt E 0 t := by
    obtain ⟨hz, hαt⟩ := hα t ht
    have hZ : HasDerivAt z (v t) t :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hαt
    have hV : HasDerivAt v (geodesicAcceleration w i (z t) (v t)) t :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hαt
    have hWt := ((hw i (z t) hz).contDiffAt ((A.chart i).open_target.mem_nhds hz)).differentiableAt (by simp)
    exact hasDerivAt_geodesic_energy_zero w i hZ hV hWt (w.positive i (z t) hz)
  have hEq : E s = E t := hI.is_const_of_deriv_eq_zero hConn
    (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hD r hr).deriv) hs ht
  have hSpeed (r : ℝ) (hr : r ∈ I) : coordinateSpeed w i (z r) (v r) = Real.sqrt (E r) := by
    dsimp only [E]
    rw [Real.sqrt_mul (w.positive i (z r) (hα r hr).1).le, Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [hSpeed s hs, hSpeed t ht, hEq]

/-- On a compact original surface, bounded original physical speed gives
one positive common lifespan. Each local trajectory retains the original
position and the exact transported chart velocity. -/
theorem uniform_original_geodesic_germs (hw : SmoothWeight M w) {S : ℝ} (hS : 0 ≤ S) :
    ∃ τ > 0, ∀ (p : M) (i : ℕ), p ∈ (A.chart i).source → ∀ (v : ℂ),
      coordinateSpeed w i ((A.chart i) p) v ≤ S →
      ∃ j : ℕ, p ∈ (A.chart j).source ∧ ∃ α : ℝ → ℂ × ℂ,
        α 0 = ((A.chart j) p,
          deriv ((A.chart i).symm.trans (A.chart j)) ((A.chart i) p) * v) ∧
        ContDiffOn ℝ ∞ α (ball 0 τ) ∧
        ∀ t ∈ ball 0 τ, (α t).1 ∈ (A.chart j).target ∧
          HasDerivAt α (chartGeodesicSpray w j (α t)) t ∧
          coordinateSpeed w j (α t).1 (α t).2 = coordinateSpeed w i ((A.chart i) p) v := by
  classical
  choose chart hChart using A.cover
  have hRadius (p : M) : ∃ r > 0, closedBall ((A.chart (chart p)) p) r ⊆ (A.chart (chart p)).target := by
    obtain ⟨R, hR, hRB⟩ := Metric.isOpen_iff.mp (A.chart (chart p)).open_target _
      ((A.chart (chart p)).map_source (hChart p))
    exact ⟨R / 2, half_pos hR, (closedBall_subset_ball (half_lt_self hR)).trans hRB⟩
  choose r hr hInside using hRadius
  let K (p : M) := closedBall ((A.chart (chart p)) p) (r p)
  have hM (p : M) : ∃ m > 0, ∀ q ∈ K p, m ≤ w.weight (chart p) q :=
    (isCompact_closedBall _ _).exists_forall_le' ((w.continuous (chart p)).mono (hInside p))
      (fun q hq => w.positive (chart p) q (hInside p hq))
  choose m hm hWeight using hM
  let B (p : M) := closedBall (0 : ℂ) (S / Real.sqrt (m p))
  let U (p : M) := (A.chart (chart p)).target ×ˢ (univ : Set ℂ)
  have hUniform (p : M) := uniform_compact_local_ode
    (f := chartGeodesicSpray w (chart p)) ((A.chart (chart p)).open_target.prod isOpen_univ)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall (0 : ℂ) _))
    (show K p ×ˢ B p ⊆ U p from prod_mono (hInside p) (subset_univ _))
    ((contDiffOn_chartGeodesicSpray w hw (chart p)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  choose time hTime hFlow using hUniform
  let V (p : M) := (A.chart (chart p)).symm '' ball ((A.chart (chart p)) p) (r p)
  have hV (p : M) : IsOpen (V p) := (A.chart (chart p)).isOpen_image_symm_of_subset_target
    isOpen_ball (ball_subset_closedBall.trans (hInside p))
  have hOwn (p : M) : p ∈ V p := ⟨(A.chart (chart p)) p, mem_ball_self (hr p), (A.chart (chart p)).left_inv (hChart p)⟩
  rcases isEmpty_or_nonempty M with hEmpty | hNE
  · exact ⟨1, zero_lt_one, fun p => False.elim (hEmpty.false p)⟩
  obtain ⟨sites, hSites⟩ := isCompact_univ.elim_finite_subcover V hV (fun p _ => mem_iUnion.mpr ⟨p, hOwn p⟩)
  have hNonempty : sites.Nonempty := by
    obtain ⟨p⟩ := hNE
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hSites (mem_univ p))
    exact ⟨q, (mem_iUnion.mp hq).1⟩
  obtain ⟨p₀, _, hMin⟩ := Finset.exists_min_image sites time hNonempty
  refine ⟨time p₀, hTime p₀, ?_⟩
  intro p i hpi v hv
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hSites (mem_univ p))
  obtain ⟨hqS, hpV⟩ := mem_iUnion.mp hq
  obtain ⟨x, hx, hxEq⟩ := hpV
  let j := chart q
  let e := A.chart j
  have hxK : x ∈ K q := ball_subset_closedBall hx
  have hpj : p ∈ e.source := hxEq ▸ e.map_target (hInside q hxK)
  have hpK : e p ∈ K q := by rw [← hxEq, e.right_inv (hInside q hxK)]; exact hxK
  let v' := deriv ((A.chart i).symm.trans e) ((A.chart i) p) * v
  have hSpeed := coordinateSpeed_transition w hpi hpj v
  have hvB : v' ∈ B q := by
    rw [mem_closedBall, dist_zero_right]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (hm q))).mpr
    rw [mul_comm]
    have hb := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hWeight q _ hpK)) (norm_nonneg v')
    apply hb.trans
    change coordinateSpeed w j (e p) v' ≤ S
    exact hSpeed ▸ hv
  obtain ⟨α, hα0, hα⟩ := hFlow q (e p, v') ⟨hpK, hvB⟩
  have hSame (t : ℝ) (ht : t ∈ ball (0 : ℝ) (time p₀)) :
      (α t).1 ∈ e.target ∧ HasDerivAt α (chartGeodesicSpray w j (α t)) t := by
    obtain ⟨hxU, hD⟩ := hα t (ball_subset_ball (hMin q hqS) ht)
    exact ⟨hxU.1, hD⟩
  have hSmooth := contDiffOn_ode_solution (contDiffOn_chartGeodesicSpray w hw j) isOpen_ball
    (fun t ht => ⟨(hSame t ht).1, mem_univ _⟩) (fun t ht => (hSame t ht).2)
  refine ⟨j, hpj, α, hα0, hSmooth, fun t ht => ⟨(hSame t ht).1, (hSame t ht).2, ?_⟩⟩
  have hConst := chart_ode_coordinateSpeed_constant w hw j isOpen_ball (convex_ball _ _).isPreconnected
    hSame ht (mem_ball_self (hTime p₀))
  rw [hα0] at hConst
  exact hConst.trans hSpeed.symm

end WP.V5.Geometry.ConformalNormal.MetricConstruction
