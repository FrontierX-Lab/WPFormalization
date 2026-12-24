import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.NeumannEnergyTarget

/-! An injective actual domain piece uses the same quotient canonical area.
The global totalized projection is measurably constructed, and its restricted
measure-preservation is proved from the original orbit area. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
variable (C : Set ℍ) (hInv : Invariant Gamma C) (hc : IsClosed C) (base : C)

include hInv hc

omit [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] in
theorem actual_domain_projection_measurable : Measurable (projection Gamma C base) := by
  classical
  have he : (Subtype.val ∘ projection Gamma C base) =
      fun z => if z ∈ C then OrbitSurface.projection Gamma z
        else OrbitSurface.projection Gamma base := by
    funext z
    by_cases hz : z ∈ C
    · simp only [Function.comp_apply, ite_eq_left hz, projection_val_of_mem Gamma C base z hz]
    · simp only [Function.comp_apply, projection, dite_eq_right hz, ite_eq_right hz]
      rfl
  apply (MeasurableEmbedding.subtype_coe
    (imageDomain_closed Gamma C hInv hc).measurableSet).measurable_comp_iff.mp
  rw [he]
  exact Measurable.ite hc.measurableSet (OrbitSurface.measurable_projection Gamma)
    measurable_const

theorem actual_domain_projection_injective_piece {S : Set ℍ} (hS : MeasurableSet S)
    (hSC : S ⊆ C) (hinj : InjOn (OrbitSurface.projection Gamma) S) :
    MeasurePreserving (projection Gamma C base) (volume.restrict S)
      ((canonicalArea Gamma C).restrict (projection Gamma C base '' S)) := by
  have hm := actual_domain_projection_measurable Gamma C hInv hc base
  refine ⟨hm, ?_⟩
  ext T hT
  rw [Measure.map_apply hm hT, Measure.restrict_apply (hm hT),
    Measure.restrict_apply hT, canonicalArea_apply Gamma C hInv hc]
  have harea := OrbitSurface.area_image Gamma ((hm hT).inter hS)
    (hinj.mono inter_subset_right)
  rw [← harea]
  congr 1
  ext x
  constructor
  · rintro ⟨z, ⟨hzT, hzS⟩, rfl⟩
    refine ⟨projection Gamma C base z, ⟨hzT, ⟨z, hzS, rfl⟩⟩, ?_⟩
    exact projection_val_of_mem Gamma C base z (hSC hzS)
  · rintro ⟨q, ⟨hqT, z, hzS, hq⟩, rfl⟩
    refine ⟨z, ⟨?_, hzS⟩, ?_⟩
    · change projection Gamma C base z ∈ T
      rwa [hq]
    · rw [← projection_val_of_mem Gamma C base z (hSC hzS), hq]

theorem actual_domain_memLp_injective_piece {S : Set ℍ} (hS : MeasurableSet S)
    (hSC : S ⊆ C) (hinj : InjOn (OrbitSurface.projection Gamma) S)
    {p : ℝ≥0∞} {u : Space Gamma C → ℂ} (hu : MemLp u p (canonicalArea Gamma C)) :
    MemLp (u ∘ projection Gamma C base) p (volume.restrict S) :=
  (hu.mono_measure Measure.restrict_le_self).comp_measurePreserving
    (actual_domain_projection_injective_piece Gamma C hInv hc base hS hSC hinj)

end WP.V5.Stage1.FermiCollar
