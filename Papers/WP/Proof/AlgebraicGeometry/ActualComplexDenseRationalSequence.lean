import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDenseChartSequence

/-! Every smooth rational point is a limit of rational points in any dense Zariski open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)

theorem dense_rational_sequence {X : Scheme.{0}} {d : ℕ}
    (p : X ⟶ ground) [SmoothOfRelativeDimension d p] (U : X.Opens)
    (hU : Dense (U : Set X)) (s : Rational p) :
    ∃ a : ℕ → Rational p, (∀ i, (a i).val (IsLocalRing.closedPoint ℂ) ∈ U) ∧
      PointLimit (fun i => (a i).val) atTop s.val := by
  obtain ⟨B, hB, j, hj, π, hπ, v, hv, he⟩ := smooth_coordinate (d := d) p s.val
  have h : v ≫ j ≫ p = 𝟙 _ := by rw [← Category.assoc, hv, s.property]
  obtain ⟨C, _, hC, hC'⟩ := LocalChart.exists_at he h
  obtain ⟨a,ha,ht⟩ := C.sequence (j ⁻¹ᵁ U) (hU.preimage j.isOpenEmbedding.isOpenMap) hC
  refine ⟨fun i => ⟨(a i).val ≫ j, by rw [Category.assoc, (a i).property]⟩, ?_, ?_⟩
  · exact fun i => ha i
  · rw [hC'] at ht
    rw [← hv]
    exact ht.comp j

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
