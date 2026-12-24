import Papers.WP.Proof.Spectral.ActualMovingTests.PositiveCoordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped Topology

/-- The actual invFunOn inverse has its reciprocal derivative and a
uniform positive first jet on the OPEN spectral interval. No endpoint
extension or closed-interval norm of the raw totalization is asserted. -/
lemma inverseCoordinate_first_jet (b : HuangMultiplier) {x : ℝ}
    (hx : x ∈ Ioo 1 b.endpoint) :
    HasDerivAt (inverseCoordinate b)
        (deriv (coordinate b) (inverseCoordinate b x))⁻¹ x ∧
      0<deriv (inverseCoordinate b) x ∧
        deriv (inverseCoordinate b) x ≤ 2/(∫ u, b.h u*u^2) := by
  let e : Icc (0:ℝ) (1/4) ≃o Icc (1:ℝ) b.endpoint :=
    { toEquiv :=
        { toFun := fun t => ⟨coordinate b t,coordinate_mapsTo b t.property⟩
          invFun := fun y => ⟨inverseCoordinate b y,inverseCoordinate_mem b y.property⟩
          left_inv := by
            intro t
            apply Subtype.ext
            exact inverseCoordinate_coordinate b t.property
          right_inv := by
            intro y
            apply Subtype.ext
            exact coordinate_inverseCoordinate b y.property }
      map_rel_iff' := by
        intro s t
        exact (coordinate_strictMonoOn b).le_iff_le s.property.1 t.property.1 }
  have hJcont : ContinuousOn (inverseCoordinate b) (Icc 1 b.endpoint) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.symm.continuous
  have hx' : x ∈ Icc 1 b.endpoint := ⟨hx.1.le,hx.2.le⟩
  have hi := inverseCoordinate_mem b hx'
  have ht : 0 < inverseCoordinate b x := by
    by_contra hn
    have hz : inverseCoordinate b x=0 := le_antisymm (le_of_not_gt hn) hi.1
    have hh := coordinate_inverseCoordinate b hx'
    rw [hz,coordinate_zero] at hh
    linarith [hx.1]
  have hl := coordinate_derivative_lower_bound b ht
  have hf : HasDerivAt (coordinate b) (deriv (coordinate b) (inverseCoordinate b x))
      (inverseCoordinate b x) := (coordinate_hasDerivAt_pos b ht).differentiableAt.hasDerivAt
  have hright : ∀ᶠ y in 𝓝 x, coordinate b (inverseCoordinate b y)=y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact coordinate_inverseCoordinate b ⟨hy.1.le,hy.2.le⟩
  have hJ := hf.of_local_left_inverse
    ((hJcont x hx').continuousAt (Icc_mem_nhds hx.1 hx.2)) hl.2.ne' hright
  refine ⟨hJ,?_,?_⟩
  · rw [hJ.deriv]
    exact inv_pos.mpr hl.2
  · rw [hJ.deriv]
    have hm : 0<(∫ u, b.h u*u^2)/2 := half_pos (second_moment_pos b)
    calc
      (deriv (coordinate b) (inverseCoordinate b x))⁻¹ ≤ ((∫ u, b.h u*u^2)/2)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le hm hl.1
      _ = 2/(∫ u, b.h u*u^2) := by simp only [inv_div]

#print axioms inverseCoordinate_first_jet
end WP.V5.Spectral.ActualMovingTests
