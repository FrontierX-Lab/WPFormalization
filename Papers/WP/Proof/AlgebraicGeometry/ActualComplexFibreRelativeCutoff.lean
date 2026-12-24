import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativePartition
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCover

/-! Smooth cutoffs around a compact part of the reference fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_cutoff {K U : Set E} (hc : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ t ∈ K, φ =ᶠ[𝓝 t] 1 := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_ball (0 : E)
  obtain ⟨V,hV,h₁,h₂⟩ :=
    normal_exists_closure_subset hc.isClosed (ho.inter isOpen_ball) (subset_inter hu hr)
  obtain ⟨W,hW,h₃,h₄⟩ := normal_exists_closure_subset hc.isClosed hV h₁
  obtain ⟨φ,hφ,_,hs,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV isClosed_closure h₄
  refine ⟨φ,hφ,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) ?_,?_,?_⟩
  · rw [hs]
    exact fun _ ht => ball_subset_closedBall (h₂ (subset_closure ht)).2
  · rw [tsupport,hs]
    exact fun _ ht => (h₂ ht).1
  intro t ht
  filter_upwards [hW.mem_nhds (h₃ ht)] with y hy
  exact (he y).mp (subset_closure hy)

theorem local_extension {K : Set E} (hc : IsCompact K) (f : E → ℝ)
    (h : ∀ t ∈ K, ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ f y) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ t ∈ K, F =ᶠ[𝓝 t] f := by
  obtain ⟨φ,hφ,hk,hs,he⟩ := compact_cutoff hc (isOpen_interior (s := {y | ContDiffAt ℝ ∞ f y}))
    (fun t ht => mem_interior_iff_mem_nhds.mpr (h t ht))
  refine ⟨φ * f,contDiff_iff_contDiffAt.mpr ?_,hk.mul_right,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport φ
    · exact hφ.contDiffAt.mul (show ContDiffAt ℝ ∞ f y from interior_subset (hs hy))
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [Pi.mul_apply,show φ z = 0 from hz,zero_mul]
  intro t ht
  filter_upwards [he t ht] with y hy
  rw [Pi.mul_apply,show φ y = 1 from hy,one_mul]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Relative
