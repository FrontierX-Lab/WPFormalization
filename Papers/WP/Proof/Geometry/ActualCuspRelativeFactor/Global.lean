import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Density

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Task2.CriticalMoving
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Manifold BigOperators ENNReal
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The complete finite cusp multiplier. The actual disjoint source
cusp theorem below proves at most one summand differs from one. -/
def capFactor (q : OrbitSurface C.lift.group) : ℝ :=
  1 + ∑ j : Fin C.atlas.count, (relativeFactor C j q-1)

lemma capFactor_eq_single (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∈ outerRegion C j) : capFactor C q = relativeFactor C j q := by
  classical
  have hs : ∑ i : Fin C.atlas.count, (relativeFactor C i q-1) = relativeFactor C j q-1 := by
    apply Finset.sum_eq_single j
    · intro i _ hij
      have hd := uniform_tails_disjoint C outerCut outerCut_pos le_rfl j i hij.symm
      have hout : q ∉ outerRegion C i := fun hi => Set.disjoint_left.mp hd hq hi
      rw [relativeFactor,dite_eq_right hout,sub_self]
    · simp
  rw [capFactor,hs]
  ring

lemma capFactor_eq_one (q : OrbitSurface C.lift.group)
    (hq : ∀j : Fin C.atlas.count, q ∉ cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) :
    capFactor C q = 1 := by
  have hs : ∑ j : Fin C.atlas.count, (relativeFactor C j q-1) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [relativeFactor_eq_one_not_inner C j q (hq j),sub_self]
  rw [capFactor,hs,add_zero]

lemma capFactor_positive (q : OrbitSurface C.lift.group) : 0 < capFactor C q := by
  classical
  by_cases hq : ∃j : Fin C.atlas.count, q ∈ outerRegion C j
  · obtain ⟨j,hj⟩ := hq
    rw [capFactor_eq_single C j q hj]
    exact relativeFactor_positive C j q
  · have he : ∀j, relativeFactor C j q = 1 := by
      intro j
      have hout : q ∉ outerRegion C j := fun h => hq ⟨j,h⟩
      rw [relativeFactor,dite_eq_right hout]
    simp only [capFactor,he,sub_self,Finset.sum_const_zero,add_zero]
    norm_num

lemma capFactor_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (capFactor C) := by
  apply contMDiff_const.add
  exact ContMDiff.sum (fun j _ => (relativeFactor_smooth C j).sub contMDiff_const)

lemma capFactor_eq_one_on_core (q : OrbitSurface C.lift.group)
    (hq : q ∈ uniformCore C normInnerCut normInnerCut_pos) : capFactor C q = 1 := by
  apply capFactor_eq_one C q
  intro j hj
  have hnot : q ∉ ⋃i : Fin C.atlas.count, range (uniformTail C i normInnerCut normInnerCut_pos) := hq
  apply hnot
  apply Set.mem_iUnion.mpr
  refine ⟨j,?_⟩
  rwa [uniform_tail_range]

lemma capFactor_eq_relative_on_inner (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∈ cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) :
    capFactor C q = relativeFactor C j q :=
  capFactor_eq_single C j q (closed_inner_subset_outer C j (subset_closure hq))

/-- Exact actual cap-area realization on the ORIGINAL quotient, from
all the actual physical cusp measures and the old core once. Empty cusp
families and every original label are retained. -/
theorem regularized_measure_eq_cap_density :
    regularizedMeasure C normInnerCut normInnerCut_pos =
      (OrbitSurface.area C.lift.group).withDensity (fun q => ENNReal.ofReal (capFactor C q)) := by
  let μ := OrbitSurface.area C.lift.group
  let w : OrbitSurface C.lift.group → ℝ≥0∞ := fun q => ENNReal.ofReal (capFactor C q)
  let K := uniformCore C normInnerCut normInnerCut_pos
  let U := fun j : Fin C.atlas.count => cuspRegion C.lift.group normInnerCut (C.atlas.generator j)
  have hsplit : μ = μ.restrict K + ∑j : Fin C.atlas.count, μ.restrict (U j) := by
    rw [source_cusp_sum_measure C normInnerCut normInnerCut_pos (normInnerCut_le_outer.trans (by norm_num)),
      Measure.restrict_add_restrict_compl (uniform_core_closed C normInnerCut normInnerCut_pos).measurableSet]
  have hcore : (μ.restrict K).withDensity w = μ.restrict K := by
    calc
      _ = (μ.restrict K).withDensity 1 := by
        apply withDensity_congr_ae
        filter_upwards [ae_restrict_mem (uniform_core_closed C normInnerCut normInnerCut_pos).measurableSet] with q hq
        simp only [w,capFactor_eq_one_on_core C q hq,Pi.one_apply,ENNReal.ofReal_one]
      _ = _ := withDensity_one
  have htail : ∀j : Fin C.atlas.count, (μ.restrict (U j)).withDensity w = cuspMeasure C j normInnerCut := by
    intro j
    rw [original_cusp_measure_eq_relative_density C j]
    apply withDensity_congr_ae
    have hU : MeasurableSet (U j) := by
      change MeasurableSet (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))
      rw [←uniform_tail_range C j normInnerCut normInnerCut_pos]
      exact (uniform_tail_range_open C j normInnerCut normInnerCut_pos).measurableSet
    filter_upwards [ae_restrict_mem hU] with q hq
    dsimp only [w]
    rw [capFactor_eq_relative_on_inner C j q hq]
  symm
  calc
    μ.withDensity w = (μ.restrict K).withDensity w +
        ∑j : Fin C.atlas.count, (μ.restrict (U j)).withDensity w := by
      calc
        _ = (μ.restrict K + ∑j : Fin C.atlas.count, μ.restrict (U j)).withDensity w :=
          congrArg (fun ν => ν.withDensity w) hsplit
        _ = _ := by
          rw [withDensity_add_measure]
          congr 1
          rw [←Measure.sum_fintype,withDensity_sum,Measure.sum_fintype]
    _ = _ := by
      rw [hcore]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => htail j)
end WP.V5.Spectral.CuspRelative
