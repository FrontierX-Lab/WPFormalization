import Papers.WP.Proof.Spectral.ActualMovingTests.GrowthOnto
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped Topology

/-- The true global inverse for the same F onIci0. Its off-range values
are irrelevant; only x>=1 and its open positive range are used below. -/
def globalInverseCoordinate (b : HuangMultiplier) : ℝ → ℝ :=
  Function.invFunOn (coordinate b) (Ici 0)

lemma globalInverseCoordinate_spec (b : HuangMultiplier) {x : ℝ} (hx : 1≤x) :
    0≤globalInverseCoordinate b x ∧ coordinate b (globalInverseCoordinate b x)=x :=
  Function.invFunOn_pos ((coordinate_bijOn_nonneg b).surjOn hx)

lemma globalInverseCoordinate_coordinate (b : HuangMultiplier) {t : ℝ} (ht : 0≤t) :
    globalInverseCoordinate b (coordinate b t)=t :=
  (coordinate_strictMonoOn b).injOn.leftInvOn_invFunOn ht

/-- Exact compatibility with the ORIGINAL source inverse on[1,a0].
The original definition is preserved; this is a proved same-object bridge. -/
lemma globalInverseCoordinate_agrees (b : HuangMultiplier) {x : ℝ}
    (hx : x ∈ Icc 1 b.endpoint) :
    globalInverseCoordinate b x=inverseCoordinate b x := by
  apply (coordinate_strictMonoOn b).injOn
    (globalInverseCoordinate_spec b hx.1).1 (inverseCoordinate_mem b hx).1
  rw [(globalInverseCoordinate_spec b hx.1).2,coordinate_inverseCoordinate b hx]

lemma globalInverseCoordinate_one (b : HuangMultiplier) : globalInverseCoordinate b 1=0 := by
  simpa only [coordinate_zero] using globalInverseCoordinate_coordinate b (t := 0) (by norm_num)

/-- Actual inverse continuity on the full closed range[1,infinity).
This is within continuity, not an ambient endpoint smoothness assertion. -/
lemma globalInverseCoordinate_continuousOn (b : HuangMultiplier) :
    ContinuousOn (globalInverseCoordinate b) (Ici 1) := by
  let e : Ici (0:ℝ) ≃o Ici (1:ℝ) :=
    { toEquiv :=
        { toFun := fun t => ⟨coordinate b t,(coordinate_bijOn_nonneg b).mapsTo t.property⟩
          invFun := fun x => ⟨globalInverseCoordinate b x,(globalInverseCoordinate_spec b x.property).1⟩
          left_inv := by
            intro t
            apply Subtype.ext
            exact globalInverseCoordinate_coordinate b t.property
          right_inv := by
            intro x
            apply Subtype.ext
            exact (globalInverseCoordinate_spec b x.property).2 }
      map_rel_iff' := by
        intro s t
        exact (coordinate_strictMonoOn b).le_iff_le s.property t.property }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.symm.continuous

/-- The global inverse genuinely extends the source inverse past a0 with
its positive uniformly bounded first derivative. Only x>1 is asserted. -/
lemma globalInverseCoordinate_firstJet (b : HuangMultiplier) {x : ℝ} (hx : 1<x) :
    HasDerivAt (globalInverseCoordinate b)
        (deriv (coordinate b) (globalInverseCoordinate b x))⁻¹ x ∧
      0<deriv (globalInverseCoordinate b) x ∧
        deriv (globalInverseCoordinate b) x ≤ 2/(∫ u, b.h u*u^2) := by
  have hi := globalInverseCoordinate_spec b hx.le
  have ht : 0 < globalInverseCoordinate b x := by
    by_contra hn
    have hz : globalInverseCoordinate b x=0 := le_antisymm (le_of_not_gt hn) hi.1
    rw [hz,coordinate_zero] at hi
    linarith [hi.2]
  have hl := coordinate_derivative_lower_bound b ht
  have hf : HasDerivAt (coordinate b) (deriv (coordinate b) (globalInverseCoordinate b x))
      (globalInverseCoordinate b x) := (coordinate_hasDerivAt_pos b ht).differentiableAt.hasDerivAt
  have hright : ∀ᶠ y in 𝓝 x, coordinate b (globalInverseCoordinate b y)=y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (globalInverseCoordinate_spec b hy.le).2
  have hJ := hf.of_local_left_inverse
    (((globalInverseCoordinate_continuousOn b) x hx.le).continuousAt (Ici_mem_nhds hx)) hl.2.ne' hright
  refine ⟨hJ,?_,?_⟩
  · rw [hJ.deriv]
    exact inv_pos.mpr hl.2
  · rw [hJ.deriv]
    have hm : 0<(∫ u, b.h u*u^2)/2 := half_pos (second_moment_pos b)
    calc
      (deriv (coordinate b) (globalInverseCoordinate b x))⁻¹ ≤ ((∫ u, b.h u*u^2)/2)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le hm hl.1
      _ = 2/(∫ u, b.h u*u^2) := by simp only [inv_div]

#print axioms globalInverseCoordinate
#print axioms globalInverseCoordinate_spec
#print axioms globalInverseCoordinate_coordinate
#print axioms globalInverseCoordinate_agrees
#print axioms globalInverseCoordinate_one
#print axioms globalInverseCoordinate_continuousOn
#print axioms globalInverseCoordinate_firstJet
end WP.V5.Spectral.ActualMovingTests
