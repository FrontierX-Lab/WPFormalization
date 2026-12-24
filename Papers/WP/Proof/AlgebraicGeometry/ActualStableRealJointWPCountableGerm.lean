import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPProjectiveIntegral

/-! A countable pointwise orbit relation of holomorphic maps is realised by one branch locally. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open Metric

theorem countable_germ {I : Type} [Countable I] {f : ℂ → ℂ} {g : I → ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ t in 𝓝 z, DifferentiableAt ℂ f t ∧
      (∀ i, DifferentiableAt ℂ (g i) t) ∧ ∃ i, f t = g i t) :
    ∃ i, f =ᶠ[𝓝 z] g i := by
  obtain ⟨r, hr, ha⟩ := Metric.mem_nhds_iff.mp h
  let U := ball z r
  have hu : z ∈ U := mem_ball_self hr
  have ho : IsOpen U := isOpen_ball
  have hf : DifferentiableOn ℂ f U := fun _ ht => (ha ht).1.differentiableWithinAt
  have hg (i : I) : DifferentiableOn ℂ (g i) U := fun _ ht =>
    ((ha ht).2.1 i).differentiableWithinAt
  let s (i : I) := {t : U | f t = g i t}
  have hs (i : I) : IsClosed (s i) :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn)
      (continuousOn_iff_continuous_domRestrict.mp (hg i).continuousOn)
  have hw : ⋃ i, s i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact Set.mem_iUnion.mpr (ha t.property).2.2
  let _ : Nonempty U := ⟨⟨z, hu⟩⟩
  let _ : BaireSpace U := ho.baireSpace
  obtain ⟨i, t, ht⟩ := nonempty_interior_of_iUnion_of_closed hs hw
  have he : f =ᶠ[𝓝 t.val] g i := by
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq t]
    exact mem_interior_iff_mem_nhds.mp ht
  have hU : IsPreconnected U := (convex_ball z r).isPreconnected
  have eq := (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((hg i).analyticOnNhd ho) hU t.property he
  exact ⟨i, (ho.eventually_mem hu).mono fun _ hb => eq hb⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
