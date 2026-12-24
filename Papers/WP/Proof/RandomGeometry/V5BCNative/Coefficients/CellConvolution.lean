import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCCoefficientMeasures

/-! Actual first-cubic disintegration in the source angle cells. The ordered
children have no orientation factor two. This is independent of every Bessel
normalization and asymptotic statement. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open MeasureTheory Set
open WP.V5.BC
open scoped ENNReal

lemma actual_branch_cell_mass (θ:ℝ) (hθ:0≤θ ∧ θ<Real.pi) (l r:WP.V5.BC.Shape) :
    WP.V5.BC.cellMeasure θ (.node () l r) univ =
      ∫⁻ q:Angle, if θ<q.1+q.2 ∧ q.1+q.2<Real.pi then
        WP.V5.BC.cellMeasure q.1 l univ * WP.V5.BC.cellMeasure q.2 r univ else 0 := by
  classical
  have he := congrArg (fun μ:Measure (Angle×Coordinates l×Coordinates r)=>μ univ)
    (map_cellMeasure_splitBranch θ l r)
  rw [Measure.map_apply (splitBranch l r).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ] at he
  rw [he,Measure.prod_apply (measurableSet_branchDomain θ l r)]
  apply lintegral_congr
  intro q
  by_cases hq:θ<q.1+q.2 ∧ q.1+q.2<Real.pi
  · have hs : Prod.mk q ⁻¹' branchDomain θ l r=
      {x:Coordinates l | WP.V5.BC.Admissible q.1 l x} ×ˢ
        {x:Coordinates r | WP.V5.BC.Admissible q.2 r x} := by
      ext x
      simp only [mem_preimage,branchDomain,mem_ofPred_eq,mem_prod]
      exact ⟨fun hx=>⟨hx.2.2.2.2.1,hx.2.2.2.2.2⟩,
        fun hx=>⟨hθ.1,hθ.2,hq.1,hq.2,hx.1,hx.2⟩⟩
    rw [hs,Measure.prod_prod,ite_eq_left hq]
    simp only [WP.V5.BC.cellMeasure,Measure.restrict_apply_univ]
  · have hs : Prod.mk q ⁻¹' branchDomain θ l r=∅ := by
      ext x
      simp only [mem_preimage,branchDomain,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun hx=>hq ⟨hx.2.2.1,hx.2.2.2.1⟩
    rw [hs,measure_empty,ite_eq_right hq]

end WP.V5.Brownian.BC.CoefficientRoot
