import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenExhaustionProfile

/-! The finite pointwise Green limit is a genuine locally uniform limit
off its original pole. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- A finite monotone Green limit converges uniformly in each sufficiently
small original disk, by applying Harnack to the nonnegative differences
of two terms and then letting the larger index tend to infinity. -/
theorem actual_green_exhaustion_locally_uniform
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q)))
    (z₀ : ℍ) (hz₀ : OrbitSurface.projection Γ z₀ ≠ o) :
    ∃ r > 0, closedBall (z₀ : ℂ) r ⊆ UpperHalfPlane.coe '' {z | OrbitSurface.projection Γ z ≠ o} ∧
      TendstoUniformlyOn (fun n => realComplexLift Γ (u n))
        (realComplexLift Γ (fun q => ⨆ n, u n q)) atTop (closedBall (z₀ : ℂ) r) := by
  let O (n : ℕ) := U n \ {o}
  let W (n : ℕ) := UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' O n)
  let F (n : ℕ) := realComplexLift Γ (u n)
  let L := realComplexLift Γ (fun q => ⨆ n, u n q)
  let c : ℂ := z₀
  have hN : OrbitSurface.projection Γ z₀ ∈ ⋃ n, U n := hCover ▸ mem_univ _
  obtain ⟨N,hN⟩ := mem_iUnion.mp hN
  have hW : IsOpen (W N) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (((hU N).sdiff isClosed_singleton).preimage (OrbitSurface.continuous_projection Γ))
  have hc : c ∈ W N := ⟨z₀,⟨hN,hz₀⟩,rfl⟩
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hW c hc
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hSub : closedBall c R ⊆ W N := (closedBall_subset_ball (half_lt_self hr)).trans hB
  have hU' (n : ℕ) (hn : N ≤ n) : W N ⊆ W n :=
    image_mono (preimage_mono fun _ hq => ⟨hUMono hn hq.1, hq.2⟩)
  have hSmall : closedBall c (R / 4) ⊆ ball c (R / 2) :=
    closedBall_subset_ball (by linarith only [hR])
  have hBig : closedBall c (R / 4) ⊆ closedBall c R := closedBall_subset_closedBall (by linarith only [hR])
  have hLim (q : ℂ) (hq : q ∈ W N) : Tendsto (fun n => F n q) atTop (𝓝 (L q)) := by
    obtain ⟨z,hz,rfl⟩ := hq
    simpa only [F, L, realComplexLift_projection] using hLimit (OrbitSurface.projection Γ z) hz.2
  have hMon (q : ℂ) (hq : q ∈ W N) : Monotone (fun n => F n q) := by
    obtain ⟨z,hz,rfl⟩ := hq
    simpa only [F, realComplexLift_projection] using hMono (OrbitSurface.projection Γ z)
  have hH (n : ℕ) (hn : N ≤ n) : HarmonicOnNhd (F n) (closedBall c R) := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := hU' n hn (hSub hq)
    exact hHarmonic n z hz
  have hD (n m : ℕ) (hn : N ≤ n) (hm : n ≤ m) (q : ℂ) (hq : q ∈ closedBall c (R / 4)) :
      F m q - F n q ≤ 3 * (F m c - F n c) := by
    have hDiff : HarmonicOnNhd (fun w => F m w - F n w) (closedBall c R) :=
      fun w hw => (hH m (hn.trans hm) w hw).sub (hH n hn w hw)
    have hPos : ∀ w ∈ sphere c R, 0 ≤ F m w - F n w := fun w hw =>
      sub_nonneg.mpr (hMon w (hSub (sphere_subset_closedBall hw)) hm)
    exact (harmonic_half_disk_harnack hR hDiff hPos (hSmall hq)).2
  have hLower (n : ℕ) (q : ℂ) (hq : q ∈ closedBall c (R / 4)) : F n q ≤ L q := by
    apply ge_of_tendsto (hLim q (hSub (hBig hq)))
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hMon q (hSub (hBig hq)) hm
  have hUpper (n : ℕ) (hn : N ≤ n) (q : ℂ) (hq : q ∈ closedBall c (R / 4)) :
      L q - F n q ≤ 3 * (L c - F n c) := by
    have hL := (hLim q (hSub (hBig hq))).sub (tendsto_const_nhds (x := F n q))
    have hR' := (tendsto_const_nhds (x := (3 : ℝ))).mul
      ((hLim c hc).sub (tendsto_const_nhds (x := F n c)))
    apply le_of_tendsto_of_tendsto hL hR'
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hD n m hn hm q hq
  refine ⟨R / 4, by positivity, ?_, ?_⟩
  · intro q hq
    obtain ⟨w,hw,rfl⟩ := hSub (hBig hq)
    exact ⟨w,hw.2,rfl⟩
  · change TendstoUniformlyOn F L atTop (closedBall c (R / 4))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop N, Metric.tendsto_nhds.mp (hLim c hc) (ε / 3) (by positivity)]
      with n hn hcε q hq
    have hLC := hLower n c (mem_closedBall_self (by positivity))
    have hL := hLower n q hq
    have hC : L c - F n c < ε / 3 := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hLC), neg_sub] at hcε
      exact hcε
    have hQ : L q - F n q < ε := (hUpper n hn q hq).trans_lt (by linarith only [hC])
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hL), abs_sub_comm (F n q) (L q)] using hQ

end WP.V5.Local.ConformalWitness.AnchoredHull
