import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCriticalValues
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! At every positive regular level the actual Green superlevel frontier is
exactly the corresponding level. This identifies the original perimeter
set in the Green coarea computation. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- The positive regular level has no missing frontier points. Nonzero
physical differential supplies the inclusion that uses regularity. -/
theorem actual_green_regular_level_eq_frontier
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ) (ho : o ∈ U)
    (u : OrbitSurface Γ → ℝ) (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (t : ℝ) (ht : 0 < t) (hReg : GreenRegularLevel Γ U o u t) :
    frontier (positiveGreenSuperlevel U o u t) = {q ∈ U \ {o} | u q = t} := by
  let D := positiveGreenSuperlevel U o u t
  obtain ⟨hOpen, hClosure⟩ := positive_green_superlevel_open_and_closure U hU o ho u hCont hBoundary hPole t ht
  have hoD : o ∈ D := ⟨ho, Or.inl rfl⟩
  have hNeigh (q : OrbitSurface Γ) (hq : q ∈ U \ {o}) : U \ {o} ∈ 𝓝 q :=
    (hU.sdiff isClosed_singleton).mem_nhds hq
  ext q
  change q ∈ frontier D ↔ q ∈ U \ {o} ∧ u q = t
  rw [hOpen.frontier_eq]
  constructor
  · intro hq
    have hqU : q ∈ U := hClosure hq.1
    have hqo : q ≠ o := fun he => hq.2 (he.symm ▸ hoD)
    have huLe : u q ≤ t := le_of_not_gt fun h => hq.2 ⟨hqU, Or.inr h⟩
    refine ⟨⟨hqU, hqo⟩, le_antisymm huLe ?_⟩
    by_contra! huLow
    have hc : ContinuousAt u q :=
      (hCont.mono (sdiff_subset_sdiff subset_closure Subset.rfl)).continuousAt
        (hNeigh q ⟨hqU, hqo⟩)
    have hLow : {w | u w < t} ∈ 𝓝 q := hc.preimage_mem_nhds (isOpen_Iio.mem_nhds huLow)
    obtain ⟨p, hp1, hp2⟩ := mem_closure_iff_nhds.mp hq.1 _ (inter_mem (hNeigh q ⟨hqU, hqo⟩) hLow)
    exact (not_lt_of_ge (le_of_lt hp1.2)) (hp2.2.resolve_left hp1.1.2)
  · rintro ⟨hq, hu⟩
    have hqD : q ∉ D := fun he => he.2.elim hq.2 fun h => (not_lt_of_ge hu.le) h
    refine ⟨?_, hqD⟩
    by_contra h
    have hMax : IsLocalMax u q := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h, hU.mem_nhds hq.1]
        with p hp hpU
      rw [hu]
      exact le_of_not_gt fun hGt => hp (subset_closure (show p ∈ D from ⟨hpU, Or.inr hGt⟩))
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    exact hReg z hq hu (real_quotient_lift_isLocalMax Γ u z hMax).fderiv_eq_zero

end WP.V5.Local.ConformalWitness.AnchoredHull
