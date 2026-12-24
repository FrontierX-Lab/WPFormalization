import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleIntegral

/-! Differentiation over a compact time interval for a real C¹ family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


theorem integral_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LocallyCompactSpace E] {x : E} {k : ℝ} (hk : 0 ≤ k)
    {F : E × ℝ → ℂ} (hf : ∀ t, ContDiffAt ℝ 1 F (x, t)) :
    ContDiffAt ℝ 1 (fun z => ∫ s in (0 : ℝ)..k, F (z, s)) x := by
  have h₀ : ({x} : Set E) ×ˢ uIcc 0 k ⊆ interior {z | ContDiffAt ℝ 1 F z} := by
    rintro ⟨y,t⟩ ⟨hy,_⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact mem_interior_iff_mem_nhds.mpr ((hf t).eventually (by simp))
  obtain ⟨U,V,ho,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_uIcc
    isOpen_interior h₀
  let D := fun w => (fderiv ℝ F w).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hs (y) (hy : y ∈ U) (t) (ht : t ∈ uIcc 0 k) : ContDiffAt ℝ 1 F (y,t) :=
    interior_subset (h (show (y,t) ∈ U ×ˢ V from ⟨hy,hv ht⟩))
  have hd (y) (hy : y ∈ U) (t) (ht : t ∈ uIcc 0 k) : ContinuousAt D (y,t) :=
    (((hs y hy t ht).fderiv_right (show 0 + 1 ≤ (1 : WithTop ℕ∞) by simp)).clm_comp
      contDiffAt_const).continuousAt
  refine contDiffAt_one_iff.mpr ⟨_,U,ho.mem_nhds (hu (mem_singleton _)),
    integral_continuousOn hk hd,?_⟩
  intro y hy
  obtain ⟨K,hK,hI,hU⟩ := exists_compact_subset ho hy
  have hD : ContinuousOn D (K ×ˢ uIcc 0 k) :=
    fun w hw => (hd _ (hU hw.1) _ hw.2).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod isCompact_uIcc).exists_bound_of_continuousOn hD
  have hc (z) (hz : z ∈ U) : ContinuousOn (fun t => F (z,t)) (uIcc 0 k) :=
    fun t ht => ((hs z hz t ht).continuousAt.comp
      (f := fun a : ℝ => (z,a)) (by fun_prop)).continuousWithinAt
  have hd' : ContinuousOn (fun t => D (y,t)) (uIcc 0 k) :=
    fun t ht => ((hd y hy t ht).comp
      (f := fun a : ℝ => (y,a)) (by fun_prop)).continuousWithinAt
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z t => F (z,t)) (F' := fun z t => D (z,t))
    (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hI)
  · exact (ho.eventually_mem hy).mono fun z hz =>
      ((hc z hz).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hc y hy).intervalIntegrable
  · exact (hd'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun t ht z hz => hC (z,t) ⟨hz,uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  exact Eventually.of_forall fun t ht z hz =>
    ((hs z (hU hz) t (uIoc_subset_uIcc ht)).differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z t)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
