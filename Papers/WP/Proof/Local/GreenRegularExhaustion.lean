import Vendor.Uniformization.Surface.Green
import Vendor.Uniformization.Surface.Fill.HoleFill
import Papers.WP.Proof.Local.ActualPlanarCapping
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DiscGreenField
import Batteries.Tactic.OpenPrivate

/-! Obtain a Green exhaustion by trimming compact shells with finitely many
closed chart discs. This does not require a globally simply connected surface. -/

noncomputable section
set_option autoImplicit false
open Set Filter Rado Uniformization
open scoped Manifold Topology
namespace WP.V5.Local.ConformalWitness.AnchoredHull

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X]

/-- A single closed coordinate disc in the complement of a compact core. -/
theorem green_exterior_patch {K : Set X} (hK : IsCompact K) (x : X) (hx : x ∉ K) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (r : ℝ), e ∈ riemannAtlas X ∧ x ∈ e.source ∧
      0 < r ∧ Metric.closedBall (e x) r ⊆ e.target ∧
      e.symm '' Metric.closedBall (e x) r ⊆ Kᶜ := by
  let e := chartAt ℂ x
  have hs : x ∈ e.source := mem_chart_source _ _
  have hm : e x ∈ e.target ∩ e.symm ⁻¹' Kᶜ :=
    ⟨e.map_source hs, show e.symm (e x) ∉ K by rwa [e.left_inv hs]⟩
  have ho := e.symm.isOpen_inter_preimage hK.isClosed.isOpen_compl
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hm)
  refine ⟨e, r, chartAt_mem_riemannAtlas x, hs, hr, hsub.trans inter_subset_left, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact (hsub hz).2

/-- Find an exterior-disc-regular open neighbourhood of the compact core
strictly inside a prescribed relatively compact neighbourhood. -/
theorem green_exterior_trim {K V : Set X} (hK : IsCompact K) (hV : IsOpen V)
    (hc : IsCompact (closure V)) (hKV : K ⊆ V) :
    ∃ D : Set X, IsOpen D ∧ K ⊆ D ∧ closure D ⊆ V ∧
      ∀ ξ ∈ frontier D, ExteriorDiskAt D ξ := by
  have hfront : IsCompact (frontier V) := hc.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hdisj (x : frontier V) : x.val ∉ K := by
    intro hx
    exact ((hV.frontier_eq ▸ x.property : x.val ∈ closure V \ V).2) (hKV hx)
  choose e r he hx hr hsub havoid using fun x : frontier V =>
    green_exterior_patch hK x.val (hdisj x)
  let A (x : frontier V) := (e x).symm '' Metric.ball (e x x.val) (r x)
  let B (x : frontier V) := (e x).symm '' Metric.closedBall (e x x.val) (r x)
  have hA (x : frontier V) : IsOpen (A x) :=
    (e x).symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hsub x))
  have hB (x : frontier V) : IsCompact (B x) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((e x).symm.continuousOn.mono (hsub x))
  have hcover : frontier V ⊆ ⋃ x, A x := by
    intro y hy
    let x : frontier V := ⟨y, hy⟩
    exact mem_iUnion.mpr ⟨x, e x x.val, Metric.mem_ball_self (hr x), (e x).left_inv (hx x)⟩
  obtain ⟨s, hs⟩ := hfront.elim_finite_subcover A hA hcover
  let P := ⋃ x ∈ s, B x
  have hP : IsClosed P := (s.finite_toSet.isCompact_biUnion (fun x _ => hB x)).isClosed
  let D := V \ P
  have ho : IsOpen D := hV.sdiff hP
  have hout (y : X) (hy : y ∈ closure D) (x : frontier V) (hxs : x ∈ s) : y ∉ A x := by
    have ht : D ⊆ (A x)ᶜ := by
      intro z hz hzA
      exact hz.2 (mem_iUnion₂.mpr ⟨x, hxs, image_mono Metric.ball_subset_closedBall hzA⟩)
    exact closure_minimal ht (hA x).isClosed_compl hy
  have hDV : closure D ⊆ V := by
    intro y hy
    by_contra hyV
    have hf : y ∈ frontier V := by
      rw [hV.frontier_eq]
      exact ⟨closure_mono (show D ⊆ V from sdiff_subset) hy, hyV⟩
    obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.mp (hs hf)
    exact hout y hy x hxs hxy
  refine ⟨D, ho, ?_, hDV, ?_⟩
  · intro y hy
    refine ⟨hKV hy, ?_⟩
    intro hyP
    obtain ⟨x, _, hxy⟩ := mem_iUnion₂.mp hyP
    exact havoid x hxy hy
  intro y hy
  rw [ho.frontier_eq] at hy
  have hp : y ∈ P := by
    by_contra h
    exact hy.2 ⟨hDV hy.1, h⟩
  obtain ⟨x, hxs, z, hz, rfl⟩ := mem_iUnion₂.mp hp
  have ht := hsub x hz
  refine ⟨e x, he x, (e x).map_target ht, e x x.val, r x, hr x, hsub x, ?_, ?_⟩
  · rw [(e x).right_inv ht]
    exact le_antisymm (Metric.mem_closedBall.mp hz) (le_of_not_gt fun h =>
      hout _ hy.1 x hxs ⟨z, Metric.mem_ball.mpr h, rfl⟩)
  · intro w hw hwB
    exact hw.1.2 (mem_iUnion₂.mpr ⟨x, hxs, e x w, Metric.ball_subset_closedBall hwB,
      (e x).left_inv hw.2⟩)


variable [LocallyConnectedSpace X] [PreconnectedSpace X] [NoncompactSpace X]

/-- Passing to the component containing the core preserves all exterior discs. -/
theorem green_regular_between {K V : Set X} (hK : IsCompact K) (hConn : IsConnected K)
    (hV : IsOpen V) (hc : IsCompact (closure V)) (hKV : K ⊆ V) :
    ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      (frontier U).Nonempty ∧ (∀ ξ ∈ frontier U, ExteriorDiskAt U ξ) ∧ K ⊆ U ∧ closure U ⊆ V := by
  obtain ⟨D, hD, hKD, hDV, hreg⟩ := green_exterior_trim hK hV hc hKV
  obtain ⟨x, hx⟩ := hConn.nonempty
  let U := connectedComponentIn D x
  have hUD : U ⊆ D := connectedComponentIn_subset D x
  have hKU : K ⊆ U := hConn.isPreconnected.subset_connectedComponentIn hx hKD
  have hUV := (closure_mono hUD).trans hDV
  have hCU : IsCompact (closure U) :=
    hc.of_isClosed_subset isClosed_closure (hUV.trans subset_closure)
  have hne : U.Nonempty := ⟨x, hKU hx⟩
  refine ⟨U, hD.connectedComponentIn, ⟨hne, isPreconnected_connectedComponentIn⟩,
    hCU, ?_, ?_, hKU, hUV⟩
  · apply nonempty_iff_ne_empty.mpr
    intro he
    rw [(isClopen_iff_frontier_eq_empty.mpr he).eq_univ hne, closure_univ] at hCU
    exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace X) ⟨hCU⟩
  intro ξ hξ
  obtain ⟨e, he, hξe, c, r, hr, ht, hcr, hmem⟩ :=
    hreg ξ (frontier_connectedComponentIn_subset hD hξ)
  exact ⟨e, he, hξe, c, r, hr, ht, hcr, fun y hy => hmem y ⟨hUD hy.1, hy.2⟩⟩

/-- Starting from an arbitrary connected relatively compact exhaustion, take
regular intermediate domains and construct an actual Green function on each.
No simple connectivity or smooth boundary hypothesis enters this step. -/
theorem green_exhaustion_of_connected (o : X) (V : ℕ → Set X)
    (hV : ∀ n, IsOpen (V n)) (hConn : ∀ n, IsConnected (V n))
    (hComp : ∀ n, IsCompact (closure (V n))) (ho : ∀ n, o ∈ V n)
    (hNest : ∀ n, closure (V n) ⊆ V (n + 1)) (hCover : ⋃ n, V n = univ) :
    ∃ (U : ℕ → Set X) (G : ℕ → X → ℝ),
      (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ IsCompact (closure (U n)) ∧
        o ∈ U n ∧ IsGreenFunction (U n) o (G n)) ∧
      (∀ n, closure (U n) ⊆ U (n + 1)) ∧ (⋃ n, U n) = univ := by
  choose U hU hC hK hf hr hsub hUp using fun n =>
    green_regular_between (hComp n) (hConn n).closure (hV (n + 1)) (hComp (n + 1)) (hNest n)
  have hmem (n : ℕ) : o ∈ U n := hsub n (subset_closure (ho n))
  choose G hG using fun n => Uniformization.exists_green_function (hU n) (hK n)
    (hC n).isPreconnected (hf n) (hr n) (hmem n)
  refine ⟨U, G, fun n => ⟨hU n, hC n, hK n, hmem n, hG n⟩,
    fun n => (hUp n).trans (subset_closure.trans (hsub (n + 1))), ?_⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, V n by rw [hCover]; exact mem_univ _)
  exact mem_iUnion.mpr ⟨n, hsub n (subset_closure hn)⟩

end WP.V5.Local.ConformalWitness.AnchoredHull

namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open InnerProductSpace IsManifold Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal ContDiff

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- An actual nested family of Green kernels on every infinite-area quotient. -/
theorem quotient_green_exhaustion (a : ℍ) (hInf : OrbitSurface.area Γ univ = ⊤) :
    let o := OrbitSurface.projection Γ a
    ∃ (U : ℕ → Set (OrbitSurface Γ)) (G : ℕ → OrbitSurface Γ → ℝ),
      (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ IsCompact (closure (U n)) ∧
        o ∈ U n ∧ IsGreenFunction (U n) o (G n)) ∧
      (∀ n, closure (U n) ⊆ U (n + 1)) ∧ (⋃ n, U n) = univ := by
  let : ConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).connectedSpace (OrbitSurface.continuous_projection Γ)
  let : LocallyConnectedSpace (OrbitSurface Γ) := ChartedSpace.locallyConnectedSpace ℂ _
  let : NoncompactSpace (OrbitSurface Γ) := ⟨fun hc => (hc.measure_lt_top
    (μ := OrbitSurface.area Γ)).ne hInf⟩
  obtain ⟨V, hV, hN, hCov⟩ := actual_native_smooth_exhaustion Γ
    WP.External.Classical.scalarPlanarSard_actual a hInf
  exact green_exhaustion_of_connected (OrbitSurface.projection Γ a) V
    (fun n => (hV n).1) (fun n => (hV n).2.1) (fun n => (hV n).2.2.1)
    (fun n => (hV n).2.2.2.1) hN hCov

/-- A local chart coordinate pulled back along the original projection is holomorphic. -/
theorem quotient_analytic_chart {e : OpenPartialHomeomorph (OrbitSurface Γ) ℂ}
    (he : e ∈ riemannAtlas (OrbitSurface Γ)) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ e.source) :
    AnalyticAt ℂ (e ∘ OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let F := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  have hF (w : ℂ) (hw : 0 < w.im) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 F w :=
    ((OrbitSurface.analytic_projection Γ _).of_le (by simp)).comp w
      (UpperHalfPlane.contMDiffAt_ofComplex hw)
  have hz' : F (z : ℂ) ∈ e.source := by
    simpa only [F, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos] using hz
  let W := {w : ℂ | 0 < w.im} ∩ F ⁻¹' e.source
  have hw : W ∈ 𝓝 (z : ℂ) := inter_mem
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)
    ((hF _ z.im_pos).continuousAt (e.open_source.mem_nhds hz'))
  have hd : DifferentiableOn ℂ (e ∘ F) W := by
    intro w h
    have h' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 e (F w) := contMDiffAt_of_mem_maximalAtlas he h.2
    exact (h'.comp w (hF _ h.1)).contDiffAt.differentiableAt one_ne_zero
      |>.differentiableWithinAt
  exact hd.analyticAt hw

theorem quotient_harmonic_lift {f : OrbitSurface Γ → ℝ} {U : Set (OrbitSurface Γ)}
    (hf : SurfaceHarmonicOn f U) (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U) :
    HarmonicAt (realComplexLift Γ f) (z : ℂ) := by
  let x := OrbitSurface.projection Γ z
  let e := chartAt ℂ x
  let F := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  have he : e ∈ riemannAtlas (OrbitSurface Γ) := chartAt_mem_riemannAtlas x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hEq : F (z : ℂ) = x := by
    simp only [F, x, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
  have hc : ContinuousAt F (z : ℂ) :=
    ((OrbitSurface.analytic_projection Γ _).comp _ (UpperHalfPlane.contMDiffAt_ofComplex
      z.im_pos)).continuousAt
  have hH : HarmonicAt (f ∘ e.symm) ((e ∘ F) (z : ℂ)) := by
    rw [Function.comp_apply, hEq]
    exact hf e he _ ⟨x, ⟨hz, hx⟩, rfl⟩
  apply (harmonicAt_congr_nhds ?_).mp (harmonicAt_comp_analyticAt hH
    (quotient_analytic_chart Γ he z hx))
  have ho : ∀ᶠ w in 𝓝 (z : ℂ), F w ∈ e.source :=
    hc.eventually (e.open_source.mem_nhds (hEq.symm ▸ hx))
  have hi : ∀ᶠ w in 𝓝 (z : ℂ), 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  filter_upwards [ho, hi] with w hw hw'
  change f (e.symm (e (F w))) = realComplexLift Γ f w
  rw [e.left_inv hw]
  let y : ℍ := ⟨w, hw'⟩
  rw [show F w = OrbitSurface.projection Γ y by
    simp only [F, y, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw']]
  exact (realComplexLift_projection Γ f y).symm


open private original_complex_hyperbolic_dist_bounds
  local_log_remainder_of_comparable_distances from
  Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DiscGreenField

/-- A holomorphic chart at an old point and the original hyperbolic metric have
comparable distances near its center. Constants here may depend on the chart. -/
theorem quotient_chart_comparable (o : OrbitSurface Γ)
    (e : OpenPartialHomeomorph (OrbitSurface Γ) ℂ)
    (he : e ∈ riemannAtlas (OrbitSurface Γ)) (ho : o ∈ e.source) :
    ∃ E F : ℝ, 0 < E ∧ 0 < F ∧
      ∀ᶠ q in 𝓝 o, ‖e q - e o‖ ≤ E * dist q o ∧ dist q o ≤ F * ‖e q - e o‖ := by
  let π := OrbitSurface.projection Γ
  let a := OrbitSurface.representative Γ o
  have ha : π a = o := OrbitSurface.representative_rightInverse Γ o
  let f := e ∘ π ∘ UpperHalfPlane.ofComplex
  have hf : DifferentiableAt ℂ f (a : ℂ) :=
    (quotient_analytic_chart Γ he a (show π a ∈ e.source from ha.symm ▸ ho)).differentiableAt
  have hfEq (w : ℍ) : f (w : ℂ) = e (π w) := by
    simp only [f, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos]
  let g := chartAt ℂ o ∘ e.symm
  have hG : DifferentiableAt ℂ g (e o) := by
    have hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 e.symm (e o) :=
      contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source ho)
    have hj : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (chartAt ℂ o) (e.symm (e o)) := by
      rw [e.left_inv ho]
      exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas o) (mem_chart_source _ _)
    exact (hj.comp _ hi).contDiffAt.differentiableAt one_ne_zero
  let J := OrbitSurface.localInverse Γ a
  have haT : a ∈ J.target :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
  have hp : ContinuousAt π a := (OrbitSurface.continuous_projection Γ).continuousAt
  have hsrc : π a ∈ e.source := ha.symm ▸ ho
  have hid : ∀ᶠ w : ℍ in 𝓝 a, g (e (π w)) = (w : ℂ) := by
    filter_upwards [J.open_target.mem_nhds haT, hp.eventually
      (e.open_source.mem_nhds hsrc)] with w hw hs
    rw [show g (e (π w)) = chartAt ℂ o (π w) by simp only [g, Function.comp_apply, e.left_inv hs],
      OrbitSurface.chartAt_eq_localInverse]
    have hJ : J (π w) = w := by
      change J (OrbitSurface.projection Γ w) = w
      rw [← OrbitSurface.localInverse_symm Γ a]
      exact J.right_inv hw
    change chartAt ℂ a (J (π w)) = (w : ℂ)
    rw [hJ]
    rfl
  have hgo : g (e o) = (a : ℂ) := by
    have hm : g (e (π a)) = (a : ℂ) := hid.self_of_nhds
    rwa [ha] at hm
  obtain ⟨C, hC, hcb⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨D, hD, hdb⟩ := hG.isBigO_sub.exists_pos
  obtain ⟨A, B, hA, hB, hb⟩ := original_complex_hyperbolic_dist_bounds a
  have hfc : ContinuousAt (e ∘ π) a := (e.continuousAt hsrc).comp hp
  have hdn := hfc.tendsto.eventually (show ∀ᶠ v in 𝓝 (e (π a)),
      ‖g v - g (e o)‖ ≤ D * ‖v - e o‖ by rw [ha]; exact hdb.bound)
  have hcn := UpperHalfPlane.continuous_coe.continuousAt.tendsto (x := a) |>.eventually hcb.bound
  obtain ⟨r, hr, hI⟩ := OrbitSurface.exists_ball_projection_isometry Γ a
  have hnear : ∀ᶠ w : ℍ in 𝓝 a,
      ‖e (π w) - e o‖ ≤ C * A * dist (π w) o ∧
      dist (π w) o ≤ B * D * ‖e (π w) - e o‖ := by
    filter_upwards [hcn, hdn, hid, hb, ball_mem_nhds _ hr] with w hw hv hg hd hwr
    have heq : dist (π w) o = dist w a := by
      rw [← ha]
      exact hI.dist_eq ⟨w, hwr⟩ ⟨a, mem_ball_self hr⟩
    change ‖f (w : ℂ) - f (a : ℂ)‖ ≤ C * ‖(w : ℂ) - (a : ℂ)‖ at hw
    rw [hfEq, hfEq, ha, ← dist_eq_norm (w : ℂ) (a : ℂ)] at hw
    change ‖g (e (π w)) - g (e o)‖ ≤ D * ‖e (π w) - e o‖ at hv
    rw [hg, hgo, ← dist_eq_norm] at hv
    rw [heq, mul_assoc, mul_assoc]
    exact ⟨hw.trans (mul_le_mul_of_nonneg_left hd.1 hC.le),
      hd.2.trans (mul_le_mul_of_nonneg_left hv hB.le)⟩
  have hpush := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.image_mem_nhds hnear
  rw [show OrbitSurface.projection Γ a = o from ha] at hpush
  refine ⟨C * A, B * D, by positivity, by positivity, ?_⟩
  filter_upwards [hpush] with q hq
  obtain ⟨w, hw, rfl⟩ := hq
  exact hw


/-- The vendor Perron solution has the unit logarithmic coefficient of the
original hyperbolic Laplacian after dividing by 2π. -/
theorem quotient_green_log_remainder (o : OrbitSurface Γ) {U : Set (OrbitSurface Γ)}
    {G : OrbitSurface Γ → ℝ} (h : IsGreenFunction U o G) :
    ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o,
      |(2 * Real.pi)⁻¹ * G q - actualGreenLogPole Γ o q| ≤ B := by
  obtain ⟨e, he, ho, heo, r, hr, _, _, H, hh, hG⟩ := h.log_pole
  obtain ⟨A, B, hA, hB, hd⟩ := quotient_chart_comparable Γ o e he ho
  let c := (2 * Real.pi)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hC : ContinuousAt H 0 := (hh 0 (mem_ball_self hr)).1.continuousAt
  have Hbd : ∀ᶠ z in 𝓝 (0 : ℂ), |H z| < |H 0| + 1 :=
    hC.abs.eventually_lt continuousAt_const (by linarith)
  have hE : Tendsto e (𝓝 o) (𝓝 0) := heo ▸ (e.continuousAt ho).tendsto
  let M := c * (|Real.log (2 * A / 2)| + |Real.log (2 * B)|)
  refine ⟨M + c * (|H 0| + 1), ?_⟩
  have hm : ∀ᶠ q in 𝓝 o, e q ∈ ball 0 r := hE.eventually (ball_mem_nhds _ hr)
  filter_upwards [self_mem_nhdsWithin, hd.filter_mono nhdsWithin_le_nhds,
    hm.filter_mono nhdsWithin_le_nhds, (hE.eventually Hbd).filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (e.open_source.mem_nhds ho)] with q hq hdq hmq hb hs
  have hne : e q ≠ 0 := fun heq => hq (e.injOn hs ho (heq.trans heo.symm))
  have hn := hG (e q) ⟨hmq, hne⟩
  rw [e.left_inv hs] at hn
  rw [heo, sub_zero] at hdq
  have hlog : |-c * Real.log ‖e q‖ - actualGreenLogPole Γ o q| ≤ M := by
    have hl := local_log_remainder_of_comparable_distances (2 * A) B
      (dist q o) (2 * ‖e q‖) (by positivity) hB (dist_pos.mpr hq) (by positivity)
      (by linarith [hdq.1]) (by nlinarith [hdq.2, norm_nonneg (e q)])
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hl
    exact hl
  change |c * G q - actualGreenLogPole Γ o q| ≤ _
  rw [hn, show c * (-Real.log ‖e q‖ + H (e q)) - actualGreenLogPole Γ o q =
    (-c * Real.log ‖e q‖ - actualGreenLogPole Γ o q) + c * H (e q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul c, abs_of_pos hc]
  exact add_le_add hlog (mul_le_mul_of_nonneg_left hb.le hc.le)


open scoped Classical in
/-- Use the same convention as the original Green comparison: zero at the
pole and outside the domain. -/
def normalizedPerron (o : OrbitSurface Γ) (U : Set (OrbitSurface Γ))
    (G : OrbitSurface Γ → ℝ) : OrbitSurface Γ → ℝ :=
  (U \ {o}).indicator fun q => (2 * Real.pi)⁻¹ * G q

theorem normalized_perron_properties (o : OrbitSurface Γ)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (ho : o ∈ U)
    (G : OrbitSurface Γ → ℝ) (h : IsGreenFunction U o G) :
    let u := normalizedPerron Γ o U G
    u o = 0 ∧ (∀ q ∉ U, u q = 0) ∧ ContinuousOn u (closure U \ {o}) ∧
      (∀ q ∈ frontier U, u q = 0) ∧
      (∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
        HarmonicAt (realComplexLift Γ u) (z : ℂ)) ∧
      ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |u q - actualGreenLogPole Γ o q| ≤ B := by
  intro u
  have hv (q : OrbitSurface Γ) (hq : q ∉ U) : u q = 0 :=
    indicator_of_notMem (fun hq' => hq hq'.1) _
  have he (q : OrbitSurface Γ) (hq : q ∈ U \ {o}) : u q = (2 * Real.pi)⁻¹ * G q :=
    indicator_of_mem hq _
  refine ⟨indicator_of_notMem (by simp) _, hv, ?_, ?_, ?_, ?_⟩
  · have hmul : ContinuousOn (fun x => (2 * Real.pi)⁻¹ * G x) (closure U \ {o}) :=
      continuousOn_const.mul h.continuousOn
    refine hmul.congr ?_
    intro q hq
    by_cases hq' : q ∈ U
    · exact he q ⟨hq', hq.2⟩
    have hqf : q ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hq.1, hq'⟩
    change u q = (2 * Real.pi)⁻¹ * G q
    rw [hv q hq', show G q = 0 from h.zero_frontier hqf, mul_zero]
  · intro q hq
    rw [hU.frontier_eq] at hq
    exact hv q hq.2
  · apply quotient_harmonic_lift
    intro e he' w hw
    obtain ⟨q, ⟨hq, hs⟩, rfl⟩ := hw
    have hh := h.harmonicOn e he' (e q) ⟨q, ⟨hq, hs⟩, rfl⟩
    apply (harmonicAt_congr_nhds ?_).mp (hh.const_smul (c := (2 * Real.pi)⁻¹))
    have hn : ∀ᶠ z in 𝓝 (e q), e.symm z ∈ U \ {o} :=
      (e.symm.continuousAt (e.map_source hs)).eventually
        ((hU.sdiff isClosed_singleton).mem_nhds (by rw [e.left_inv hs]; exact hq))
    filter_upwards [hn] with z hz
    exact (he _ hz).symm
  obtain ⟨B, hb⟩ := quotient_green_log_remainder Γ o h
  refine ⟨B, ?_⟩
  filter_upwards [hb, nhdsWithin_le_nhds (hU.mem_nhds ho), self_mem_nhdsWithin] with q hq hu hn
  rw [he q ⟨hu, hn⟩]
  exact hq


/-- All analytic and geometric data of the finite-domain Green exhaustion
apart from its integration-by-parts identity, with the normalization of X.7. -/
theorem normalized_green_exhaustion (a : ℍ) (hInf : OrbitSurface.area Γ univ = ⊤) :
    let o := OrbitSurface.projection Γ a
    ∃ (U : ℕ → Set (OrbitSurface Γ)) (u : ℕ → OrbitSurface Γ → ℝ),
      (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ IsCompact (closure (U n)) ∧ o ∈ U n) ∧
      (∀ n, closure (U n) ⊆ U (n + 1)) ∧ (⋃ n, U n) = univ ∧
      (∀ n, u n o = 0) ∧ (∀ n q, q ∉ U n → u n q = 0) ∧
      (∀ n, ContinuousOn (u n) (closure (U n) \ {o})) ∧
      (∀ n q, q ∈ frontier (U n) → u n q = 0) ∧
      (∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
        HarmonicAt (realComplexLift Γ (u n)) (z : ℂ)) ∧
      (∀ n, ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |u n q - actualGreenLogPole Γ o q| ≤ B) ∧
      (∀ n, Tendsto (u n) (𝓝[≠] o) atTop) ∧
      (∀ n q, q ∈ U n \ {o} → 0 ≤ u n q) ∧ ∀ q, Monotone (fun n => u n q) := by
  intro o
  obtain ⟨U, G, h, hN, hC⟩ := quotient_green_exhaustion Γ a hInf
  let u (n : ℕ) := normalizedPerron Γ o (U n) (G n)
  have hs (n : ℕ) := normalized_perron_properties Γ o _ (h n).1 (h n).2.2.2.1
    _ (h n).2.2.2.2
  have hV (n : ℕ) := (hs n).1
  have hE (n : ℕ) := (hs n).2.1
  have hCont (n : ℕ) := (hs n).2.2.1
  have hB (n : ℕ) := (hs n).2.2.2.1
  have hH (n : ℕ) := (hs n).2.2.2.2.1
  have hR (n : ℕ) := (hs n).2.2.2.2.2
  exact ⟨U, u, fun n => ⟨(h n).1, (h n).2.1, (h n).2.2.1, (h n).2.2.2.1⟩, hN, hC,
    hV, hE, hCont, hB, hH, hR, actual_normalized_dirichlet_green_family_monotone Γ o U
      (fun n => (h n).1) (fun n => (h n).2.1) (fun n => (h n).2.2.1)
      (fun n => (h n).2.2.2.1) hN u hV hE hCont hB hH hR⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
