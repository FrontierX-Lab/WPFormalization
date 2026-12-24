import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitAwayPole
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCapacityTest

/-! The original anchored argument yields positive capacity of a compact
neighborhood by testing the same finite-domain Green source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- Native compact-test capacity. The C¹ tests have compact support and
are identically one on a neighborhood of the compact set. -/
def nativeSmoothDirichletCapacity
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set (OrbitSurface Γ)) : ℝ≥0∞ :=
  ⨅ (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ))
    (_ : HasCompactSupport v)
    (_ : ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ K ⊆ V ∧ EqOn v (fun _ => 1) V),
    smoothTestDirichletEnergy Γ v hv

/-- On the actual quotient every compact neighborhood of the pole has
positive native capacity when the same finite Dirichlet family exists
and the anchored large-area inequality holds. -/
theorem actual_green_exhaustion_positive_capacity_of_unit_sources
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
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) (hKo : o ∈ interior K) :
    0 < nativeSmoothDirichletCapacity Γ K := by
  have h := actual_green_exhaustion_positive_harmonic_limit_of_unit_sources Γ hArea o U hU
    hConn hCompact ho hUMono hCover u hMono hExt hCont hBoundary hPole hHarmonic hUnit hPos
    V κ hV hκ hIso
  obtain ⟨M,hM,hExterior⟩ := actual_green_exhaustion_bounded_outside_compact Γ o U hU hConn hCompact
    ho u hMono hExt hCont hBoundary hPole hHarmonic (fun p hp => (h.1 p hp).1) h.2 K hK hKo
  have hB : (ENNReal.ofReal (M + 1))⁻¹ ≤ nativeSmoothDirichletCapacity Γ K := by
    unfold nativeSmoothDirichletCapacity
    refine le_iInf fun v => le_iInf fun hv => le_iInf fun hSupp => le_iInf fun hOne => ?_
    have hS : tsupport v ⊆ ⋃ n, U n := hCover ▸ subset_univ _
    obtain ⟨n,hn⟩ := hSupp.elim_directed_cover U hU hS hUMono.directed_le
    exact actual_green_compact_test_energy_lower Γ (U n) (hU n) (hCompact n) o (ho n) (u n)
      (hCont n) (hBoundary n) (hPole n) (hHarmonic n) (hUnit n) (hPos n)
      K hK.isClosed.measurableSet (interior_subset hKo) M hM (hExterior n) v hv hSupp hn hOne
  exact (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).trans_le hB

end WP.V5.Local.ConformalWitness.AnchoredHull
