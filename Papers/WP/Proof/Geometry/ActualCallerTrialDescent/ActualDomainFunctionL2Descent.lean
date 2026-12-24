import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualDomainInjectiveCell

/-! Reverse L2 transport through an actual injective domain piece. The
measurability of the descended quotient function on this piece follows from
the real injective Borel chart and the actual canonical area. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem actual_domain_piece_memLp (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hC : IsClosed C) (base : C)
    (S : Set ℍ) (hS : MeasurableSet S) (hSC : S ⊆ C)
    (hinj : InjOn (OrbitSurface.projection Gamma) S)
    (u : Space Gamma C → ℂ)
    (hu : MemLp (u ∘ projection Gamma C base) 2 (volume.restrict S)) :
    MemLp u 2 ((canonicalArea Gamma C).restrict (projection Gamma C base '' S)) := by
  let mu : Measure S := Measure.comap ((↑) : S → ℍ) volume
  let piS : S → Space Gamma C := S.domRestrict (projection Gamma C base)
  have hcont : Continuous piS := by
    apply continuous_induced_rng.mpr
    have he : (Subtype.val ∘ piS) = OrbitSurface.projection Gamma ∘ ((↑) : S → ℍ) := by
      funext z
      exact projection_val_of_mem Gamma C base z (hSC z.property)
    rw [he]
    exact (OrbitSurface.continuous_projection Gamma).comp continuous_subtype_val
  have hpi : Function.Injective piS := by
    intro x y hxy
    apply Subtype.ext
    apply hinj x.property y.property
    have he := congrArg (fun q : Space Gamma C => q.val) hxy
    simpa only [piS, domRestrict_apply, Function.comp_apply,
      projection_val_of_mem Gamma C base x (hSC x.property),
      projection_val_of_mem Gamma C base y (hSC y.property)] using he
  have hemb : MeasurableEmbedding piS :=
    (continuousOn_iff_continuous_domRestrict.mpr hcont).measurableEmbedding hS
      (fun x hx y hy he => congrArg Subtype.val (hpi
        (show piS ⟨x, hx⟩ = piS ⟨y, hy⟩ from he)))
  have hsub : MemLp ((u ∘ projection Gamma C base) ∘ ((↑) : S → ℍ)) 2 mu := by
    apply (MeasurableEmbedding.subtype_coe hS).memLp_map_measure_iff.mp
    simpa only [mu, map_comap_subtype_coe hS] using hu
  have hmap : Measure.map piS mu =
      (canonicalArea Gamma C).restrict (projection Gamma C base '' S) := by
    change Measure.map (projection Gamma C base ∘ ((↑) : S → ℍ)) mu = _
    rw [← Measure.map_map (actual_domain_projection_measurable Gamma C hInv hC base)
      measurable_subtype_coe,
      show Measure.map ((↑) : S → ℍ) mu = volume.restrict S from map_comap_subtype_coe hS volume]
    exact (actual_domain_projection_injective_piece Gamma C hInv hC base hS hSC hinj).map_eq
  rw [← hmap]
  exact hemb.memLp_map_measure_iff.mpr hsub

end WP.V5.Stage1.FermiCollar
