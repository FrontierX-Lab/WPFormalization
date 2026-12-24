import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitPositive

/-! The same finite Green kernels are uniformly bounded everywhere outside
a fixed genuine compact neighborhood of the pole. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem original_continuousAt_of_continuous_lift
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (v : OrbitSurface Γ → ℝ)
    (z : ℍ) (hF : ContinuousAt (realComplexLift Γ v) (z : ℂ)) :
    ContinuousAt v (OrbitSurface.projection Γ z) := by
  have hComp := hF.comp UpperHalfPlane.continuous_coe.continuousAt
  have hEq : (realComplexLift Γ v) ∘ UpperHalfPlane.coe = v ∘ OrbitSurface.projection Γ :=
    funext fun w => realComplexLift_projection Γ v w
  rw [hEq] at hComp
  apply tendsto_def.mpr
  intro s hs
  have hN : (v ∘ OrbitSurface.projection Γ) ⁻¹' s ∈ 𝓝 z :=
    hComp.preimage_mem_nhds hs
  have hImage := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.image_mem_nhds hN
  exact mem_of_superset hImage (by rintro _ ⟨w,hw,rfl⟩; exact hw)

theorem actual_green_harmonic_field_continuous_away_pole
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : OrbitSurface Γ)
    (v : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ≠ o →
      HarmonicAt (realComplexLift Γ v) (z : ℂ)) :
    ContinuousOn v ({o} : Set (OrbitSurface Γ))ᶜ := by
  intro q hq
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  exact (original_continuousAt_of_continuous_lift Γ v z (hHarmonic z hq).1.continuousAt).continuousWithinAt

/-- The finite Green family is bounded on the entire original surface
outside a single compact neighborhood of the pole. Positive superlevel
connectedness propagates the compact boundary bound to the whole exterior. -/
theorem actual_green_exhaustion_bounded_outside_compact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (U : ℕ → Set (OrbitSurface Γ))
    (hU : ∀ n, IsOpen (U n)) (hConn : ∀ n, IsConnected (U n))
    (hCompact : ∀ n, IsCompact (closure (U n))) (ho : ∀ n, o ∈ U n)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hPole : ∀ n, Tendsto (u n) (𝓝[≠] o) atTop)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q)))
    (hLiftLim : ∀ z : ℍ, OrbitSurface.projection Γ z ≠ o →
      HarmonicAt (realComplexLift Γ (fun q => ⨆ n, u n q)) (z : ℂ))
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) (hKo : o ∈ interior K) :
    ∃ M : ℝ, 0 < M ∧ ∀ n q, q ∉ K → u n q ≤ M := by
  let L (q : OrbitSurface Γ) := ⨆ n, u n q
  have hCL := actual_green_harmonic_field_continuous_away_pole Γ o L hLiftLim
  have hFK : frontier K ⊆ K := by
    intro p hp
    simpa only [hK.isClosed.closure_eq] using frontier_subset_closure hp
  have hF : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hFK
  have hN : frontier K ⊆ ({o} : Set (OrbitSurface Γ))ᶜ :=
    fun q hq hqo => hq.2 ((show q = o from hqo).symm ▸ hKo)
  have hC := hF.image_of_continuousOn (hCL.mono hN)
  obtain ⟨B,hB⟩ := hC.bddAbove
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hFB (n : ℕ) (q : OrbitSurface Γ) (hq : q ∈ frontier K) : u n q ≤ M := by
    have hq₀ : q ≠ o := hN hq
    have hv : u n q ≤ L q := by
      apply ge_of_tendsto (hLimit q hq₀)
      filter_upwards [eventually_ge_atTop n] with m hm
      exact hMono q hm
    exact hv.trans ((hB (mem_image_of_mem L hq)).trans (le_max_right _ _))
  refine ⟨M,hM,?_⟩
  intro n q hq
  by_contra! hLarge
  have hqU : q ∈ U n := by
    by_contra hn
    rw [hExt n q hn] at hLarge
    exact hM.not_gt hLarge
  let D := positiveGreenSuperlevel (U n) o (u n) M
  have hDop : o ∈ D := ⟨ho n,Or.inl rfl⟩
  have hDq : q ∈ D := ⟨hqU,Or.inr hLarge⟩
  let : PreconnectedSpace (U n) := isPreconnected_iff_preconnectedSpace.mp (hConn n).isPreconnected
  have hD := actual_green_positive_superlevel_connected Γ (U n) (hU n) (hCompact n) o (ho n)
    (u n) (hCont n) (hBoundary n) (hPole n) (hHarmonic n) M hM
  have hDisj : Disjoint D (frontier K) := disjoint_left.mpr fun p hp hpF =>
    hp.2.elim (fun h => hN hpF h) (fun h => (hFB n p hpF).not_gt h)
  have hUnion : D ⊆ interior K ∪ Kᶜ := by
    intro p hp
    by_cases h : p ∈ K
    · by_contra hn
      have hFr : p ∈ frontier K := ⟨subset_closure h, fun hi => hn (Or.inl hi)⟩
      exact disjoint_left.mp hDisj hp hFr
    · exact Or.inr h
  obtain ⟨p,_,hp,hp'⟩ := hD.isPreconnected (interior K) Kᶜ isOpen_interior hK.isClosed.isOpen_compl
    hUnion ⟨o,hDop,hKo⟩ ⟨q,hDq,hq⟩
  exact hp' (interior_subset hp)

end WP.V5.Local.ConformalWitness.AnchoredHull
