import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitHarmonic

/-! Positivity of the actual finite harmonic limit everywhere off its pole. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- Every actual quotient ball of positive radius contains a noncentral point. -/
theorem exists_punctured_quotient_ball
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (r : ℝ) (hr : 0 < r) :
    ∃ q ∈ ball o r, q ≠ o := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ o
  obtain ⟨ρ,hρ,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  let s := min ρ r
  have hs : 0 < s := lt_min hρ hr
  let V := UpperHalfPlane.coe '' ball z s
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hz : (z : ℂ) ∈ V := ⟨z,mem_ball_self hs,rfl⟩
  have hE : ∀ᶠ w : ℂ in 𝓝[≠] (z : ℂ), w ∈ V ∧ w ≠ (z : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hz), self_mem_nhdsWithin] with w hw he
    exact ⟨hw,he⟩
  obtain ⟨_, ⟨w,hw,rfl⟩, hne⟩ := hE.exists
  have hwρ : w ∈ ball z ρ := ball_subset_ball (min_le_left _ _) hw
  have hzρ : z ∈ ball z ρ := mem_ball_self hρ
  refine ⟨OrbitSurface.projection Γ w, ?_, ?_⟩
  · exact (OrbitSurface.dist_projection_le Γ w z).trans_lt
      (lt_of_lt_of_le hw (min_le_right _ _))
  · intro he
    have hx := hIso.injective (a₁ := ⟨w,hwρ⟩) (a₂ := ⟨z,hzρ⟩) he
    exact hne (congrArg (fun w : ball z ρ => (w.val : ℂ)) hx)

/-- The finite monotone Dirichlet limit is strictly positive everywhere off
the original pole, by the pole growth and the original Harnack chain. -/
theorem actual_green_exhaustion_limit_pos
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hPole : Tendsto (u 0) (𝓝[≠] o) atTop)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q)))
    (p : OrbitSurface Γ) (hp : p ≠ o) : 0 < ⨆ n, u n p := by
  have hNear := hPole.eventually_gt_atTop (1 : ℝ)
  rw [eventually_nhdsWithin_iff] at hNear
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp hNear
  obtain ⟨q, hq, hqo⟩ := exists_punctured_quotient_ball Γ o r hr
  have h1 : 1 < u 0 q := hR hq hqo
  obtain ⟨c,hc,hChain⟩ := actual_green_exhaustion_harnack Γ o U hU hUMono hCover u hHarmonic hPos
    q hqo p hp
  have hC : c ≤ ⨆ n, u n p := by
    apply ge_of_tendsto (hLimit p hp)
    filter_upwards [hChain] with n hn
    have hQ : 1 ≤ u n q := h1.le.trans (hMono q (Nat.zero_le n))
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ hc.le : c ≤ c * u n q).trans hn
  exact hc.trans_le hC

/-- Original anchored isoperimetry forces the actual finite-domain Green
family to converge to one finite positive harmonic field. -/
theorem actual_green_exhaustion_positive_harmonic_limit_of_unit_sources
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hArea : OrbitSurface.area Γ univ = ⊤) (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hConn : ∀ n, IsConnected (U n)) (hCompact : ∀ n, IsCompact (closure (U n)))
    (ho : ∀ n, o ∈ U n) (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hPole : ∀ n, Tendsto (u n) (𝓝[≠] o) atTop)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hUnit : ∀ n, HasGreenUnitSource Γ (U n) o (u n) (hHarmonic n))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface Γ), IsOpen D → IsConnected D → IsCompact (closure D) → o ∈ D →
      HasNativeSmoothBoundary Γ D → V ≤ (OrbitSurface.area Γ D).toReal →
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    let L (q : OrbitSurface Γ) := ⨆ n, u n q
    (∀ p ≠ o, Tendsto (fun n => u n p) atTop (𝓝 (L p)) ∧ 0 < L p) ∧
      (∀ z : ℍ, OrbitSurface.projection Γ z ≠ o → HarmonicAt (realComplexLift Γ L) (z : ℂ)) := by
  let L (q : OrbitSurface Γ) := ⨆ n, u n q
  have hLimit := actual_green_exhaustion_tendsto_of_unit_sources Γ hArea o U hU hConn hCompact
    ho hUMono hCover u hMono hExt hCont hBoundary hPole hHarmonic hUnit hPos V κ hV hκ hIso
  exact ⟨fun p hp => ⟨hLimit p hp, actual_green_exhaustion_limit_pos Γ o U hU hUMono hCover u hMono
    (hPole 0) hHarmonic hPos hLimit p hp⟩,
    actual_green_exhaustion_limit_harmonic Γ o U hU hUMono hCover u hMono hHarmonic hLimit⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
