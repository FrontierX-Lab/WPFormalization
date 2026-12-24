import Math.Analysis.CompactPositiveMinmax.ComplexPlaneRellich
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreCutoffBounds
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CutoffMassComparison
import Math.Analysis.CompactPositiveMinmax.LocalizedCompactOperator
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! Compact restriction of the actual quotient graph to its actual compact region. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal UpperHalfPlane MatrixGroups Topology NNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Analysis.CompactMinmax WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem smooth_square_integrable_continuous {u : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) : Continuous u := by
  apply (OrbitSurface.continuous_iff Γ u).mpr
  have h := hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z ↦ z.im_pos)
  refine h.congr (fun z ↦ ?_)
  change ActualPDE.zeroExtendedLift Γ u (z : ℂ) = u (OrbitSurface.projection Γ z)
  rw [ActualPDE.zeroExtendedLift, dite_eq_left (show 0 < (z : ℂ).im from z.im_pos)]

set_option maxHeartbeats 1600000 in
-- The proof combines the chosen core representatives with two compactness estimates.
/-- Original compact-core pairs with bounded graph coordinates have
precompact restrictions to every actual compact subset of the quotient. -/
theorem totallyBounded_quotient_restricted_compactCore
    (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K) (C : ℝ) (hC : 0 ≤ C) :
    TotallyBounded ((fun p : H Γ × H Γ ↦ quotientL2Restrict Γ K p.1) ''
      {p | p ∈ compactCorePairs Γ ∧ ‖p.1‖ ≤ C ∧ ‖p.2‖ ≤ C}) := by
  let o := UpperHalfPlane.I
  obtain ⟨R, hKT⟩ := hK.isBounded.subset_closedBall (OrbitSurface.projection Γ o)
  obtain ⟨χ, hχ, hχS, hOne, M, E, hM, hE, hBound⟩ :=
    exists_compact_core_cutoff_bounds Γ o R C hC
  obtain ⟨a, ha, hComparison⟩ := exists_quotient_restricted_mass_le_cutoff Γ o R K hKT χ hOne
  let Cut := ((↑) : ℍ → ℂ) '' closedBall o (R + 1)
  have hCut : IsCompact Cut := (isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe
  obtain ⟨R', hCutB⟩ := hCut.isBounded.subset_closedBall (0 : ℂ)
  let D := {p : H Γ × H Γ | p ∈ compactCorePairs Γ ∧ ‖p.1‖ ≤ C ∧ ‖p.2‖ ≤ C}
  choose u hu hU hSmooth hSupport hTS hMass hDeriv using fun p : D ↦
    hBound p.1 p.2.1 p.2.2.1 p.2.2.2
  let F (p : D) (z : ℂ) : ℂ := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ (u p) z
  have hLp (p : D) : MemLp (F p) 2 volume :=
    (hSmooth p).continuous.memLp_of_hasCompactSupport (hSupport p)
  let lift (p : D) : Lp ℂ 2 (volume : Measure ℂ) := (hLp p).toLp (F p)
  have hLift : TotallyBounded (range lift) := by
    apply totallyBounded_of_complex_plane_smooth_energy _ (R := R') (M := Real.sqrt M)
      (Λ := Real.sqrt E) (Real.sqrt_nonneg _)
    · rintro _ ⟨p, rfl⟩
      rw [← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      change ‖(hLp p).toLp (F p)‖ ^ 2 ≤ M
      rw [complexLp_norm_sq_eq_integral (hLp p)]
      exact hMass p
    · rintro _ ⟨p, rfl⟩
      refine ⟨F p, (hSmooth p).of_le (by simp), (hTS p).trans (hχS.trans hCutB),
        (hLp p).coeFn_toLp.symm, ?_⟩
      rw [Real.sq_sqrt hE]
      exact hDeriv p
  let mass (p : D) := quotientL2Restrict Γ K p.1.1
  have hDist (p q : D) : dist (mass p) (mass q) ≤ a⁻¹ * dist (lift p) (lift q) := by
    have h := hComparison (u p) (u q) (smooth_square_integrable_continuous Γ (hu p))
      (smooth_square_integrable_continuous Γ (hu q)) (hu p).2 (hu q).2
      (hSmooth p).continuous (hSmooth q).continuous (hLp p) (hLp q)
    rwa [hU p, hU q] at h
  let weight : ℝ≥0 := ⟨a⁻¹, inv_nonneg.mpr ha.le⟩
  have hTotal : TotallyBounded (range mass) :=
    totallyBounded_of_finite_local_masses mass (fun _ : Fin 1 ↦ lift) (fun _ ↦ weight)
      (fun _ ↦ hLift) (fun p q ↦ by
        change dist (mass p) (mass q) ≤ ∑ _ : Fin 1, (weight : ℝ) * dist (lift p) (lift q)
        rw [Fin.sum_univ_one]
        exact hDist p q)
  refine hTotal.subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨⟨p, hp⟩, rfl⟩

/-- The actual graph-closed Laplacian retains compact restriction to every
actual compact subset, with the two original graph norms bounded. -/
theorem totallyBounded_quotient_restricted_closedGraph
    (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K) (C : ℝ) (hC : 0 ≤ C) :
    TotallyBounded ((fun p : H Γ × H Γ ↦ quotientL2Restrict Γ K p.1) ''
      {p | p ∈ closedDifferentialGraph Γ ∧ ‖p.1‖ ≤ C ∧ ‖p.2‖ ≤ C}) := by
  let F (p : H Γ × H Γ) := quotientL2Restrict Γ K p.1
  let S := {p : H Γ × H Γ | p ∈ compactCorePairs Γ ∧ ‖p.1‖ ≤ C + 1 ∧ ‖p.2‖ ≤ C + 1}
  have hF : Continuous F := (quotientL2Restrict Γ K).continuous.comp continuous_fst
  have hS : TotallyBounded (F '' S) :=
    totallyBounded_quotient_restricted_compactCore Γ K hK (C + 1) (by positivity)
  refine hS.closure.subset ?_
  rintro _ ⟨p, ⟨hp, hp₀, hp₁⟩, rfl⟩
  let U := {q : H Γ × H Γ | ‖q.1‖ < C + 1 ∧ ‖q.2‖ < C + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hpU : p ∈ U := ⟨hp₀.trans_lt (lt_add_one C), hp₁.trans_lt (lt_add_one C)⟩
  have hpCore : p ∈ closure (compactCoreGraph Γ : Set (H Γ × H Γ)) := hp
  have hpUS := hU.inter_closure (show p ∈ U ∩ closure (compactCoreGraph Γ : Set (H Γ × H Γ))
    from ⟨hpU, hpCore⟩)
  have hSub : U ∩ (compactCoreGraph Γ : Set (H Γ × H Γ)) ⊆ S := by
    intro q hq
    exact ⟨(WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ q).mp hq.2,
      hq.1.1.le, hq.1.2.le⟩
  exact mem_closure_image hF.continuousAt (closure_mono hSub hpUS)

/-- The same compact restriction bound, expressed on the literal partial
operator domain and its positive Laplacian. -/
theorem totallyBounded_quotient_restricted_laplacian_domain
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K) (C : ℝ) (hC : 0 ≤ C) :
    TotallyBounded ((fun u : (laplacian Γ hG).domain ↦ quotientL2Restrict Γ K u.val) ''
      {u | ‖u.val‖ ≤ C ∧ ‖(laplacian Γ hG) u‖ ≤ C}) := by
  refine (totallyBounded_quotient_restricted_closedGraph Γ K hK C hC).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  have hGraph := (laplacian Γ hG).mem_graph u
  rw [laplacian_graph] at hGraph
  exact ⟨(u.val, (laplacian Γ hG) u), ⟨hGraph, hu.1, hu.2⟩, rfl⟩

end WP.V5.Task2.CriticalMoving.ActualOperator
