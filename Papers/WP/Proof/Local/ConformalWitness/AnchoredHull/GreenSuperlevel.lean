import Papers.WP.Proof.External.V5HarmonicMaximum
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.ComponentClosure
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.ActualQuotientGradient

/-! The connected positive Dirichlet Green levels used in (X.7).
Harmonicity is expressed on the literal conformal lift of the quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter InnerProductSpace
open scoped UpperHalfPlane Topology MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CylinderArea WP.V5.Stage1.FermiCollar

/-- The singular pole belongs to each positive level without choosing a
finite real value for the Green function there. -/
def positiveGreenSuperlevel {X : Type*} (U : Set X) (o : X) (u : X → ℝ) (t : ℝ) : Set X :=
  {q | q ∈ U ∧ (q = o ∨ t < u q)}

theorem positive_green_superlevel_open_and_closure
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (U : Set X) (hU : IsOpen U) (o : X) (ho : o ∈ U) (u : X → ℝ)
    (hCont : ContinuousOn u (closure U \ {o})) (hBoundary : ∀ q ∈ frontier U, u q = 0)
    (hPole : Tendsto u (𝓝[≠] o) atTop) (t : ℝ) (ht : 0 < t) :
    let D := positiveGreenSuperlevel U o u t
    IsOpen D ∧ closure D ⊆ U := by
  let D := positiveGreenSuperlevel U o u t
  have hDU : D ⊆ U := fun _ hq => hq.1
  have hOpen : IsOpen D := isOpen_iff_mem_nhds.mpr fun q hq => by
    by_cases he : q = o
    · subst q
      have hHigh := hPole.eventually_gt_atTop t
      rw [eventually_nhdsWithin_iff] at hHigh
      filter_upwards [hU.mem_nhds ho, hHigh] with q hqU hqHigh
      exact ⟨hqU, or_iff_not_imp_left.mpr hqHigh⟩
    · have hO : IsOpen (U \ {o}) := hU.sdiff isClosed_singleton
      have hc : ContinuousAt u q :=
        (hCont.mono (sdiff_subset_sdiff subset_closure Subset.rfl)).continuousAt
          (hO.mem_nhds ⟨hq.1, he⟩)
      have hh : ∀ᶠ w in 𝓝 q, t < u w :=
        hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hq.2.resolve_left he))
      filter_upwards [hU.mem_nhds hq.1, hh] with w hw hwHigh
      exact ⟨hw, Or.inr hwHigh⟩
  refine ⟨hOpen, ?_⟩
  intro q hqD
  by_contra hqU
  have hqCl : q ∈ closure U := closure_mono hDU hqD
  have hqF : q ∈ frontier U := hU.frontier_eq.symm ▸ ⟨hqCl, hqU⟩
  have hqo : q ≠ o := fun he => hqU (he.symm ▸ ho)
  have hc := hCont q ⟨hqCl, hqo⟩
  have hLow : ∀ᶠ w in 𝓝[closure U \ {o}] q, u w < t :=
    hc.eventually (isOpen_Iio.mem_nhds (by rw [hBoundary q hqF]; exact ht))
  rw [eventually_nhdsWithin_iff] at hLow
  let T := {w | w ∈ closure U \ {o} → u w < t}
  have hN : T ∩ ({o} : Set X)ᶜ ∈ 𝓝 q :=
    inter_mem hLow (isClosed_singleton.isOpen_compl.mem_nhds hqo)
  obtain ⟨w, hwN, hwD⟩ := mem_closure_iff_nhds.mp hqD _ hN
  have hlt : u w < t := hwN.1 ⟨subset_closure hwD.1, hwN.2⟩
  exact hlt.not_gt (hwD.2.resolve_left hwN.2)

private theorem positive_superlevel_connected_of_local_max
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]
    (U : Set X) [PreconnectedSpace U] (o : X) (ho : o ∈ U)
    (u : X → ℝ) (hCont : ContinuousOn u (closure U \ {o}))
    (hStrong : ∀ q ∈ U \ {o}, IsLocalMax u q → ∀ᶠ w in 𝓝 q, u w = u q) (t : ℝ)
    (hCompact : IsCompact (closure U))
    (hDOpen : IsOpen (positiveGreenSuperlevel U o u t))
    (hDU : closure (positiveGreenSuperlevel U o u t) ⊆ U) :
    IsConnected (positiveGreenSuperlevel U o u t) := by
  let D := positiveGreenSuperlevel U o u t
  have hoD : o ∈ D := ⟨ho, Or.inl rfl⟩
  have hEq : D = connectedComponentIn D o := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    intro q hq
    by_contra hqo
    let A := connectedComponentIn D q
    have hAOpen : IsOpen A := hDOpen.connectedComponentIn
    have hAq : q ∈ A := mem_connectedComponentIn hq
    have hA : A ⊆ D := connectedComponentIn_subset _ _
    have hACl : closure A ⊆ U := (closure_mono hA).trans hDU
    have hAo : o ∉ closure A := by
      intro h
      have hIn : o ∈ A := closure_connectedComponentIn_inter_subset D q ⟨h, hoD⟩
      exact hqo ((connectedComponentIn_eq hIn) ▸ hAq)
    have hContA : ContinuousOn u (closure A) :=
      hCont.mono (fun w hw => ⟨subset_closure (hACl hw), fun he => hAo (he ▸ hw)⟩)
    have hK : IsCompact (closure A) := hCompact.of_isClosed_subset isClosed_closure
      (hACl.trans subset_closure)
    obtain ⟨p, hp, hMax⟩ := hK.exists_isMaxOn ⟨q, subset_closure hAq⟩ hContA
    have hqp : q ≠ o := fun he => hAo (he ▸ subset_closure hAq)
    have hpHigh : t < u p := (hq.2.resolve_left hqp).trans_le (hMax (subset_closure hAq))
    let M := closure A ∩ u ⁻¹' {u p}
    have hMp : p ∈ M := ⟨hp, rfl⟩
    have hMClosed : IsClosed M :=
      hContA.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
    have hMA : M ⊆ A := by
      rintro w ⟨hw, he⟩
      apply closure_connectedComponentIn_inter_subset D q
      exact ⟨hw, hACl hw, Or.inr (show t < u w from he.symm ▸ hpHigh)⟩
    have hMOpen : IsOpen M := isOpen_iff_mem_nhds.mpr fun w hw => by
      have hwA := hMA hw
      have he : u w = u p := hw.2
      have hLoc : IsLocalMax u w := by
        filter_upwards [hAOpen.mem_nhds hwA] with v hv
        exact (hMax (subset_closure hv)).trans_eq he.symm
      have hwO : w ∈ U \ {o} := ⟨hACl hw.1, fun he => hAo (he ▸ hw.1)⟩
      filter_upwards [hAOpen.mem_nhds hwA, hStrong w hwO hLoc] with v hv h
      exact ⟨subset_closure hv, h.trans he⟩
    have hV : IsClopen (Subtype.val ⁻¹' M : Set U) :=
      ⟨hMClosed.preimage continuous_subtype_val, hMOpen.preimage continuous_subtype_val⟩
    have hAll := hV.eq_univ ⟨⟨p, hACl hp⟩, hMp⟩
    have hO : (⟨o, ho⟩ : U) ∈ (Subtype.val ⁻¹' M : Set U) := hAll.symm ▸ mem_univ _
    exact hAo hO.1
  change IsConnected D
  refine ⟨⟨o, hoD⟩, ?_⟩
  rw [hEq]
  exact isPreconnected_connectedComponentIn

/-- A local maximum on the native quotient remains a local maximum for
the same real function in its open conformal upper-half-plane chart. -/
theorem real_quotient_lift_isLocalMax
    (Γ : Subgroup SL(2, ℝ)) (u : OrbitSurface Γ → ℝ) (z : ℍ)
    (hMax : IsLocalMax u (OrbitSurface.projection Γ z)) :
    IsLocalMax (realComplexLift Γ u) (z : ℂ) := by
  change ∀ᶠ w in 𝓝 (z : ℂ), realComplexLift Γ u w ≤ realComplexLift Γ u (z : ℂ)
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, Filter.eventually_map]
  simp only [realComplexLift_projection]
  exact (OrbitSurface.continuous_projection Γ).continuousAt.eventually hMax

/-- The original harmonic lift transfers the local maximum principle to its quotient. -/
theorem quotient_harmonic_locally_constant_at_max
    (Γ : Subgroup SL(2, ℝ)) (u : OrbitSurface Γ → ℝ) (z : ℍ)
    (hH : HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hMax : IsLocalMax u (OrbitSurface.projection Γ z)) :
    ∀ᶠ w in 𝓝 (OrbitSurface.projection Γ z), u w = u (OrbitSurface.projection Γ z) := by
  have hh := WP.External.V5Classical.harmonic_eventually_eq_of_isLocalMax hH
    (real_quotient_lift_isLocalMax Γ u z hMax)
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, Filter.eventually_map] at hh
  rw [← (OrbitSurface.isOpenQuotientMap_projection Γ).map_nhds_eq z, Filter.eventually_map]
  simpa only [realComplexLift_projection] using hh

/-- The literal positive superlevel in the complete original quotient is
connected. Its pole belongs to the domain, its ordinary chart values
are harmonic away from the pole, and the Dirichlet boundary value is zero. -/
theorem actual_green_positive_superlevel_connected
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) [PreconnectedSpace U] (hU : IsOpen U)
    (hCompact : IsCompact (closure U)) (o : OrbitSurface Γ) (ho : o ∈ U)
    (u : OrbitSurface Γ → ℝ) (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (t : ℝ) (ht : 0 < t) : IsConnected (positiveGreenSuperlevel U o u t) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  obtain ⟨hOpen, hClosure⟩ := positive_green_superlevel_open_and_closure U hU o ho u hCont hBoundary hPole t ht
  refine positive_superlevel_connected_of_local_max U o ho u hCont ?_ t hCompact hOpen hClosure
  intro q hq hmax
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  exact quotient_harmonic_locally_constant_at_max Γ u z (hHarmonic z hq) hmax

end WP.V5.Local.ConformalWitness.AnchoredHull
