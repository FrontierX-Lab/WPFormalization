import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenExhaustion
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenNativeHarnack
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCoareaSlabs

/-! The native exhaustion combines the original isoperimetric threshold
with the actual Green profiles rather than taking a separate Harnack or
uniform-area assumption. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_green_exhaustion_finite_of_uniform_profiles
    (hArea : OrbitSurface.area Γ univ = ⊤) (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hFinite : ∀ n, OrbitSurface.area Γ (U n) ≠ ⊤)
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (M : ℝ) (hM : 0 ≤ M)
    (hProfile : ∀ n, greenSuperlevelArea Γ (U n) o (u n) 1 ≤ M) :
    ∀ p ≠ o, ∃ B : ℝ, ∀ n, u n p ≤ B := by
  have hBound (n : ℕ) :
      (OrbitSurface.area Γ) {q | q ≠ o ∧ 1 < u n q} ≤ ENNReal.ofReal M := by
    have hSub : {q | q ≠ o ∧ 1 < u n q} ⊆ positiveGreenSuperlevel (U n) o (u n) 1 := by
      intro q hq
      have hqU : q ∈ U n := by
        by_contra hn
        exact (by simpa only [hExt n q hn] using hq.2 : (1 : ℝ) < 0).not_gt zero_lt_one
      exact ⟨hqU, Or.inr hq.2⟩
    refine (measure_mono hSub).trans ?_
    have hFin := ne_top_of_le_ne_top (hFinite n)
      (measure_mono (fun _ hq => hq.1 : positiveGreenSuperlevel (U n) o (u n) 1 ⊆ U n))
    exact (ENNReal.le_ofReal_iff_toReal_le hFin hM).mpr (hProfile n)
  exact exhaustion_bounded_of_uniform_level (OrbitSurface.area Γ) hArea o
    (native_quotient_area_singleton_zero Γ o) u hMono
    (actual_green_exhaustion_harnack Γ o U hU hUMono hCover u hHarmonic hPos) M hBound

/-- Starting from the literal analytic slab identities on each domain, the
actual increasing Green functions have a finite limit away from the pole
whenever the original large-area isoperimetric estimate holds. -/
theorem actual_green_exhaustion_finite_of_slabs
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
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface Γ), IsOpen D → IsConnected D → IsCompact (closure D) → o ∈ D →
      V ≤ (OrbitSurface.area Γ D).toReal →
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    let T (n : ℕ) (t : ℝ) := frontier (positiveGreenSuperlevel (U n) o (u n) t)
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let w (n : ℕ) := greenGradientNorm Γ (U n) o (u n) (hHarmonic n)
    let F (n : ℕ) (t : ℝ) := ∫ q in T n t, w n q ∂H
    let I (n : ℕ) (t : ℝ) := ∫ q in T n t, (w n q)⁻¹ ∂H
    let v (n : ℕ) := greenSuperlevelArea Γ (U n) o (u n)
    (∀ n a b, 0 < a → a ≤ b → IntervalIntegrable (F n) volume a b) →
    (∀ n a b, 0 < a → a ≤ b → (∫ t in a..b, F n t) = b - a) →
    (∀ n a b, 0 < a → a ≤ b → IntervalIntegrable (I n) volume a b) →
    (∀ n a b, 0 < a → a ≤ b → v n a - v n b = ∫ t in a..b, I n t) →
    ∀ p ≠ o, ∃ B : ℝ, ∀ n, u n p ≤ B := by
  dsimp only
  intro hFInt hF hIInt hI
  let M := max V (κ ^ 2)⁻¹
  have hFinite (n : ℕ) : OrbitSurface.area Γ (U n) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt (hCompact n).measure_lt_top).ne
  refine actual_green_exhaustion_finite_of_uniform_profiles Γ hArea o U hU hFinite
    hUMono hCover u hMono hExt hHarmonic hPos M (hV.le.trans (le_max_left _ _)) ?_
  intro n
  let : PreconnectedSpace (U n) := isPreconnected_iff_preconnectedSpace.mp (hConn n).isPreconnected
  have hProfile := actual_green_superlevel_bound_of_slabs Γ (U n) o (u n) (hU n)
    (hCompact n) (hFinite n) (ho n) (hCont n) (hBoundary n) (hPole n) (hHarmonic n)
    V κ hV hκ hIso (hFInt n) (hF n) (hIInt n) (hI n) 1 zero_lt_one
  simpa only [M, mul_one] using hProfile

/-- The original finite-domain Green family has a finite pointwise limit
off its pole from the anchored large-area isoperimetric inequality. The
same family's distributional unit sources give the required finite-domain
coarea and profile estimates. -/
theorem actual_green_exhaustion_tendsto_of_unit_sources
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
      HasNativeSmoothBoundary Γ D → V ≤ (OrbitSurface.area Γ D).toReal → κ * (OrbitSurface.area Γ D).toReal ≤
        (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    ∀ p ≠ o, Tendsto (fun n => u n p) atTop (𝓝 (⨆ n, u n p)) := by
  let M := max V (κ ^ 2)⁻¹
  have hFinite (n : ℕ) : OrbitSurface.area Γ (U n) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt (hCompact n).measure_lt_top).ne
  have hProf (n : ℕ) : greenSuperlevelArea Γ (U n) o (u n) 1 ≤ M := by
    let : PreconnectedSpace (U n) := isPreconnected_iff_preconnectedSpace.mp (hConn n).isPreconnected
    have h := actual_green_superlevel_bound_of_unit_source Γ (U n) (hU n) (hCompact n)
      o (ho n) (u n) (hCont n) (hBoundary n) (hPole n) (hHarmonic n) (hUnit n)
      V κ hV hκ hIso 1 zero_lt_one
    simpa only [M, mul_one] using h
  have hB := actual_green_exhaustion_finite_of_uniform_profiles Γ hArea o U hU hFinite
    hUMono hCover u hMono hExt hHarmonic hPos M (hV.le.trans (le_max_left _ _)) hProf
  intro p hp
  obtain ⟨B,hB⟩ := hB p hp
  apply tendsto_atTop_ciSup (hMono p)
  exact ⟨B, forall_mem_range.mpr hB⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
