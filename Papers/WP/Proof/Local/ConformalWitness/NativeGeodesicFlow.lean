import Papers.WP.Proof.Local.FrameRight.Measure
import Papers.WP.Proof.Local.Joint.FrameBase
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Mathlib.Dynamics.Ergodic.Ergodic

/-! The actual unit-speed geodesic flow on the effective quotient of
oriented frames, with its original physical Liouville measure. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

/-- Right multiplication by the actual unit-speed diagonal flow on the
oriented frame quotient of this original complete hyperbolic surface. -/
def nativeGeodesicFlow (Γ : SurfaceGroup) (t : ℝ) : FrameBundle Γ → FrameBundle Γ :=
  frameRight Γ (QuotientGroup.mk (diagonal t) : PSL2)

private theorem diagonal_zero : diagonal 0 = 1 := by
  have h : diagonal 0 * 1 = diagonal 0 * diagonal 0 := by
    rw [mul_one,← diagonal_add,add_zero]
  exact (mul_left_cancel h).symm

@[simp] theorem native_geodesicFlow_zero (Γ : SurfaceGroup) (q : FrameBundle Γ) :
    nativeGeodesicFlow Γ 0 q = q := by
  induction q using Quotient.inductionOn with
  | h x =>
    change nativeGeodesicFlow Γ 0 (frameProjection Γ x) = frameProjection Γ x
    simp only [nativeGeodesicFlow,frameRight_projection,diagonal_zero,QuotientGroup.mk_one,mul_one]

theorem native_geodesicFlow_add (Γ : SurfaceGroup) (s t : ℝ) (q : FrameBundle Γ) :
    nativeGeodesicFlow Γ (s+t) q = nativeGeodesicFlow Γ t (nativeGeodesicFlow Γ s q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    change nativeGeodesicFlow Γ (s+t) (frameProjection Γ x) =
      nativeGeodesicFlow Γ t (nativeGeodesicFlow Γ s (frameProjection Γ x))
    simp only [nativeGeodesicFlow,frameRight_projection,diagonal_add,QuotientGroup.mk_mul,mul_assoc]

private theorem continuous_diagonal : Continuous diagonal := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  have hE : Continuous (fun t : ℝ => Real.exp (t/2)) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  have hI : Continuous (fun t : ℝ => (Real.exp (t/2))⁻¹) :=
    hE.inv₀ fun _ => Real.exp_ne_zero _
  change Continuous (fun t : ℝ => (diagonal t).val i j)
  simp_rw [diagonal_val]
  fin_cases i <;> fin_cases j
  · exact hE
  · exact continuous_const
  · exact continuous_const
  · exact hI

/-- Joint continuity in the physical time and frame, for the original
quotient topology. -/
theorem native_geodesicFlow_continuous (Γ : SurfaceGroup) :
    Continuous (fun p : ℝ × FrameBundle Γ => nativeGeodesicFlow Γ p.1 p.2) := by
  have hπ : IsOpenQuotientMap (frameProjection Γ) := MulAction.isOpenQuotientMap_quotientMk
  apply ((IsOpenQuotientMap.id (X := ℝ)).prodMap hπ).continuous_comp_iff.mp
  change Continuous (fun p : ℝ × PSL2 =>
    frameProjection Γ (p.2 * (QuotientGroup.mk (diagonal p.1) : PSL2)))
  exact (continuous_frameProjection Γ).comp (continuous_snd.mul
    ((QuotientGroup.continuous_mk.comp continuous_diagonal).comp continuous_fst))

private theorem axis_zero_eq_I : axis 0 = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im
  · simp [axis]
  · simp [axis]

/-- The exact base trajectory is the quotient of the actual transformed
unit-speed hyperbolic line on the universal cover. -/
theorem native_geodesicFlow_base (Γ : SurfaceGroup) (g : PSL2) (t : ℝ) :
    frameBase Γ (nativeGeodesicFlow Γ t (frameProjection Γ g)) =
      projection Γ (g • axis t) := by
  rw [nativeGeodesicFlow,frameRight_projection,frameBase_projection,mul_smul,
    WP.V5.RootedHolonomy.psl_mk_smul,← axis_zero_eq_I,diagonal_axis,zero_add]

theorem native_geodesicFlow_lift_isometry (g : PSL2) :
    Isometry (fun t : ℝ => g • axis t) := by
  induction g using Quotient.inductionOn with
  | h a =>
    have he : (fun t : ℝ => (QuotientGroup.mk a : PSL2) • axis t) =
        (fun w : ℍ => a • w) ∘ axis :=
      funext fun t => WP.V5.RootedHolonomy.psl_mk_smul a (axis t)
    rw [he]
    exact (isometry_smul ℍ a).comp isometry_axis

/-- The unnormalized Liouville measure with ordinary angular arclength.
The fixed frame measure uses angular probability and physical area. -/
def nativeLiouvilleMeasure (Γ : SurfaceGroup) : Measure (FrameBundle Γ) :=
  ENNReal.ofReal (2*Real.pi) • frameMeasure Γ

theorem native_geodesicFlow_liouville_preserving (Γ : SurfaceGroup) (t : ℝ) :
    MeasurePreserving (nativeGeodesicFlow Γ t) (nativeLiouvilleMeasure Γ)
      (nativeLiouvilleMeasure Γ) := by
  have h := actual_frameRight_measurePreserving Γ (QuotientGroup.mk (diagonal t) : PSL2)
  refine ⟨h.measurable,?_⟩
  rw [nativeLiouvilleMeasure,nativeGeodesicFlow,Measure.map_smul _ h.measurable.aemeasurable,h.map_eq]

/-- The time group in Mathlib's ergodic-action interface is the additive
real group, written multiplicatively for its scalar action. -/
@[instance_reducible]
def nativeGeodesicFlowAction (Γ : SurfaceGroup) : MulAction (Multiplicative ℝ) (FrameBundle Γ) where
  smul t := nativeGeodesicFlow Γ t.toAdd
  one_smul := native_geodesicFlow_zero Γ
  mul_smul t s q := by
    change nativeGeodesicFlow Γ (t.toAdd+s.toAdd) q =
      nativeGeodesicFlow Γ t.toAdd (nativeGeodesicFlow Γ s.toAdd q)
    rw [add_comm]
    exact native_geodesicFlow_add Γ s.toAdd t.toAdd q

/-- The additive time action preserves the physical Liouville measure. -/
theorem native_geodesicFlow_action_invariant (Γ : SurfaceGroup) :
    let := nativeGeodesicFlowAction Γ
    SMulInvariantMeasure (Multiplicative ℝ) (FrameBundle Γ) (nativeLiouvilleMeasure Γ) := by
  let := nativeGeodesicFlowAction Γ
  refine ⟨fun t S hS => ?_⟩
  exact (native_geodesicFlow_liouville_preserving Γ t.toAdd).measure_preimage hS.nullMeasurableSet

/-- Ergodicity of the whole one-parameter flow on the original
unnormalized Liouville measure. Mathlib uses a.e. invariant sets. -/
def nativeGeodesicFlowErgodic (Γ : SurfaceGroup) : Prop :=
  let := nativeGeodesicFlowAction Γ
  ErgodicSMul (Multiplicative ℝ) (FrameBundle Γ) (nativeLiouvilleMeasure Γ)

end WP.V5.Local.ConformalWitness
