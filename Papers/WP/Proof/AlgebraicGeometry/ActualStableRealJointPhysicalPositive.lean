import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalFourDefect

/-! Positive mass of the physical FN domain and each marked quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

theorem positiveCoordinates_pos (g n : ℕ) :
    0 < positiveCoordinateMeasure g n Set.univ := by
  have hU : IsOpen (fnPositiveCone g n) := by
    unfold fnPositiveCone
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)
  have he := congrArg (fun μ : Measure (FNCoordinateSpace g n) => μ Set.univ)
    (positiveCoordinateMeasure_map g n)
  simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ] at he
  rw [he]
  exact hU.measure_pos volume ⟨(origin g n).val,(origin g n).property⟩

theorem stableMass_pos (S : Fixed) : 0 < S.ν Set.univ := by
  have h := measuredOrbitCharts_lintegral_group_sum S.μ S.ν S.proj S.section_exists.choose
    S.measurable_proj S.section_exists.choose_spec.1 S.section_exists.choose_spec.2
    S.orbit S.preserving S.measured (fun _ => 1) measurable_const
  have he := (S.coordinate_marked rfl rfl).measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at he
  apply pos_of_ne_zero
  intro hz
  rw [Measure.measure_univ_eq_zero.mp hz,lintegral_zero_measure,lintegral_const,one_mul,he] at h
  exact (positiveCoordinates_pos S.g S.n).ne h

theorem actualWP_mass_pos (S : Fixed) :
    0 < (actualWPModuliMeasure S.g S.n S.L Set.univ).toReal := by
  rw [← S.measure_volume]
  exact ENNReal.toReal_pos (stableMass_pos S).ne' (measure_ne_top _ _)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
