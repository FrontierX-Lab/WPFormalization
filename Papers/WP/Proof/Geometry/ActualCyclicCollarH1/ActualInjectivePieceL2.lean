import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualSurfacePeriodicTrace

/-! L2 descent on a genuine injective Borel quotient piece. Measurability of
the descended function is derived from the actual measurable embedding and
area pushforward; it is not postulated as a new geometric field. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel

theorem actual_quotient_piece_memLp (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {s : Set ℍ} (hs : MeasurableSet s) (hinj : InjOn (OrbitSurface.projection Γ) s)
    (u : OrbitSurface Γ → ℂ)
    (hsource : MemLp (u ∘ OrbitSurface.projection Γ) 2 (volume.restrict s)) :
    MemLp u 2 ((OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' s)) := by
  let mu : Measure s := Measure.comap ((↑) : s → ℍ) volume
  let piS : s → OrbitSurface Γ := s.domRestrict (OrbitSurface.projection Γ)
  have he : MeasurableEmbedding piS :=
    ContinuousOn.measurableEmbedding hs (OrbitSurface.continuous_projection Γ).continuousOn hinj
  have hsub : MemLp ((u ∘ OrbitSurface.projection Γ) ∘ ((↑) : s → ℍ)) 2 mu := by
    apply (MeasurableEmbedding.subtype_coe hs).memLp_map_measure_iff.mp
    simpa only [mu, map_comap_subtype_coe hs] using hsource
  have hmap : Measure.map piS mu =
      (OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' s) := by
    change Measure.map (OrbitSurface.projection Γ ∘ ((↑) : s → ℍ)) mu = _
    rw [← Measure.map_map (OrbitSurface.measurable_projection Γ) measurable_subtype_coe,
      show Measure.map ((↑) : s → ℍ) mu = volume.restrict s from map_comap_subtype_coe hs volume]
    exact (OrbitSurface.measurePreserving_projection_area_restrict Γ hs hinj).map_eq
  rw [← hmap]
  exact he.memLp_map_measure_iff.mpr hsub

end WP.V5.Stage1.FermiCollar
