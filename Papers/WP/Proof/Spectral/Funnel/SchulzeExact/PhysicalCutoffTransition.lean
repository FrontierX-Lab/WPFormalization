import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! The compact transition is the actual radial band of the original
end multiplier. Near every other point it is constant. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- A measured end chart only needs to cover the physical radial
transition. The smooth cutoff is locally constant off that compact band. -/
theorem physical_cutoff_locally_constant_off_transition {X : Type*} [TopologicalSpace X]
    (O : Set X) (hO : IsOpen O) (u rad : X → ℝ) (A B : ℝ) (hAB : A < B)
    (hSupp : tsupport u ⊆ O) (hRad : ContinuousOn rad O)
    (hRead : ∀ q ∈ O, u q = physicalEndExteriorCutoff A B (rad q))
    (K : Set X) (hBand : ∀ q ∈ O, rad q ∈ Icc A B → q ∈ K) :
    ∀ q ∉ K, ∃ a : ℝ, u =ᶠ[𝓝 q] fun _ => a := by
  intro q hq
  by_cases hqO : q ∈ O
  · have hC := (hRad q hqO).continuousAt (hO.mem_nhds hqO)
    have hN : ∀ᶠ p in 𝓝 q, p ∈ O := hO.mem_nhds hqO
    have hR : rad q ∉ Icc A B := fun h => hq (hBand q hqO h)
    rcases lt_or_ge (rad q) A with hLeft | hRight
    · refine ⟨0,?_⟩
      filter_upwards [hN,hC (Iio_mem_nhds hLeft)] with p hp hpL
      exact (hRead p hp).trans (physical_end_cutoffs_left hAB (mem_Iio.mp hpL).le).1
    · have hRgt : B < rad q := lt_of_not_ge (fun h => hR ⟨hRight,h⟩)
      refine ⟨1,?_⟩
      filter_upwards [hN,hC (Ioi_mem_nhds hRgt)] with p hp hpR
      exact (hRead p hp).trans (physical_end_cutoffs_right hAB (mem_Ioi.mp hpR).le).1
  · refine ⟨0,?_⟩
    have hN : (tsupport u)ᶜ ∈ 𝓝 q := (isClosed_tsupport u).isOpen_compl.mem_nhds
      (show q ∉ tsupport u from fun h => hqO (hSupp h))
    filter_upwards [hN] with p hp
    exact image_eq_zero_of_notMem_tsupport hp

/-- The physical period chart covers the compact transition without
requiring the end complement or the multiplier to have compact support. -/
theorem exists_compact_physical_cutoff_transition {X : Type*} [TopologicalSpace X]
    (O : Set X) (hO : IsOpen O) (u rad : X → ℝ) (A B : ℝ) (hAB : A < B)
    (hSupp : tsupport u ⊆ O) (hRad : ContinuousOn rad O)
    (hRead : ∀ q ∈ O, u q = physicalEndExteriorCutoff A B (rad q))
    (p : ℝ × ℝ → X) (hp : ContinuousOn p (Icc A B ×ˢ Icc 0 1))
    (hCover : ∀ q ∈ O, rad q ∈ Icc A B → ∃ t ∈ Icc (0 : ℝ) 1, p (rad q, t) = q) :
    ∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, ∃ a : ℝ, u =ᶠ[𝓝 q] fun _ => a := by
  refine ⟨p '' (Icc A B ×ˢ Icc 0 1), (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hp,
    physical_cutoff_locally_constant_off_transition O hO u rad A B hAB hSupp hRad hRead _ ?_⟩
  intro q hq hR
  obtain ⟨t,ht,h⟩ := hCover q hq hR
  exact ⟨(rad q, t),⟨hR,ht⟩,h⟩

end WP.V5.Spectral.SchulzeExact
