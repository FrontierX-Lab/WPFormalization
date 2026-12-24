import Papers.WP.Proof.Geometry.ActualUnitCuspDisplacement
import Papers.WP.Proof.Local.SurfaceRooting.CuspOccupation

/-! The exact unit clipping depth is a joint Borel observable of the
effective surface group and the original physical point. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SurfaceRooting
open WP.V5.Local.BallBorel WP.V5.Local.TupleIntegral WP.V5.Stage1
open WP.Geometry.HyperbolicModel hiding OrbitSurface
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local instance clippingLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance clippingLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- The actual depth of vertical unit-cusp clipping is jointly Borel.
Every strict superlevel is the original short-parabolic event at that
same based point, with reciprocal height `exp (-u)`. -/
theorem measurable_actual_unit_cusp_projection_depth {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (g : ∀ a, ParabolicCuspClass (l a).group → primitiveParabolics (l a).group)
    (P : ∀ a, ParabolicCuspClass (l a).group → SL(2,ℝ))
    (T : ∀ a, SLOrbitSurface (l a).group → SLOrbitSurface (l a).group)
    (hClass : ∀ a c, Quotient.mk (parabolicCuspSetoid (l a).group) (g a c) = c)
    (hFrame : ∀ a c, inFrame (P a c) (g a c).val = unipotent 1 ∨
      inFrame (P a c) (g a c).val = -unipotent 1)
    (hVert : ∀ a c z, z ∈ horoballStrip 1 1 →
      T a (projection (l a).group (P a c • z)) =
        physicalHorocyclePoint (l a).group (P a c) 1 (by norm_num) z.re)
    (hId : ∀ a x, (∀ c, x ∉ projection (l a).group '' ((fun z : ℍ => P a c • z) '' horoballStrip 1 1)) →
      T a x = x)
    (hRange : ∀ a, range (T a) =
      (⋃ c, projection (l a).group '' ((fun z : ℍ => P a c • z) '' horoballStrip 1 1))ᶜ) :
    Measurable (fun q : A × ℍ => dist (projection (l q.1).group q.2) (T q.1 (projection (l q.1).group q.2))) := by
  let based (q : A × ℍ) := reframedSurface (G q.1) (modelFrame (q.2,0))
  have hBased : Measurable based :=
    measurable_reframedSurface.comp ((hG.comp measurable_fst).prodMk
      (continuous_modelFrame.measurable.comp (measurable_snd.prodMk measurable_const)))
  apply measurable_of_Ioi
  intro u
  by_cases hu : 0 ≤ u
  · let E := shortParabolicRootEvent (2 * Real.arsinh (Real.exp (-u) / 2))
    have hE := (measurableSet_shortParabolicRootEvent (2 * Real.arsinh (Real.exp (-u) / 2))).preimage
      (measurable_subtype_coe.comp hBased)
    convert hE using 1
    ext q
    change projection (l q.1).group q.2 ∈ {x | u < dist x (T q.1 x)} ↔ (based q).val ∈ E
    rw [actual_unit_cusp_displacement_superlevel (l q.1).group (g q.1) (P q.1) (T q.1)
      (hFrame q.1) (hVert q.1) (hId q.1) (hRange q.1) u hu]
    rw [← show 1 / Real.exp (-u) = Real.exp u by simp [Real.exp_neg]]
    rw [actual_cusp_occupation_iff_primitive_short_displacement (l q.1).group (g q.1) (P q.1)
      (hClass q.1) (hFrame q.1) _ (Real.exp_pos _) q.2, primitive_short_parabolic_iff_short_parabolic]
    exact (reframe_cusp_event_iff_lift_at (G q.1) (l q.1) (modelFrame (q.2,0))
      q.2 (modelFrame_smul_I (q.2,0)) _).symm
  · have hAll : {q : A × ℍ | u < dist (projection (l q.1).group q.2)
        (T q.1 (projection (l q.1).group q.2))} = univ :=
      eq_univ_of_forall fun _ => (lt_of_not_ge hu).trans_le dist_nonneg
    change MeasurableSet {q : A × ℍ | u < dist (projection (l q.1).group q.2)
      (T q.1 (projection (l q.1).group q.2))}
    rw [hAll]
    exact MeasurableSet.univ

end WP.V5.Spectral.ActualFilledNormal
