import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! The compact cutoff's squared partition glues across the moving
physical boundary where the actual exterior multiplier is one. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- On an open core interior the squared cutoff has its exact finite
localized formula. On the open exterior it vanishes, and the same
continuous formula vanishes at the transition. -/
theorem continuousOn_moving_squared_core {X : Type*} [TopologicalSpace X]
    (D U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (core envelope : X → ℝ) (hEnv : ContinuousOn envelope D)
    (hCore : ∀ p ∈ D, 0 ≤ core p ∧ core p ≤ envelope p)
    (hInterior : ∀ p ∈ D ∩ U, core p = envelope p)
    (hExterior : ∀ p ∈ D ∩ V, core p = 0)
    (hFrontier : ∀ p ∈ D, p ∉ U → p ∉ V → envelope p = 0) :
    ContinuousOn core D := by
  intro p hp
  by_cases hpU : p ∈ U
  · have hE : core =ᶠ[𝓝[D] p] envelope := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hU.mem_nhds hpU)] with x hxD hxU
      exact hInterior x ⟨hxD,hxU⟩
    exact (hEnv p hp).congr_of_eventuallyEq hE (hInterior p ⟨hp,hpU⟩)
  by_cases hpV : p ∈ V
  · have hE : core =ᶠ[𝓝[D] p] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hV.mem_nhds hpV)] with x hxD hxV
      exact hExterior x ⟨hxD,hxV⟩
    exact continuousWithinAt_const.congr_of_eventuallyEq hE (hExterior p ⟨hp,hpV⟩)
  have h0 : envelope p = 0 := hFrontier p hp hpU hpV
  have hc : core p = 0 := le_antisymm ((hCore p hp).2.trans_eq h0) (hCore p hp).1
  change Tendsto core (𝓝[D] p) (𝓝 (core p))
  rw [hc]
  have hE : Tendsto envelope (𝓝[D] p) (𝓝 0) := h0 ▸ hEnv p hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hCore x hx).1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hCore x hx).2

end WP.V5.Spectral.SchulzeExact
