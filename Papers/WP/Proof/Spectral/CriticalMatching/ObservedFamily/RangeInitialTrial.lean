import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.FirstCuspCoreBand
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.MovingBandObservation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ObservedFamily
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MovingObservation WP.V5.Stage1.CuspObservation
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Local
open scoped UpperHalfPlane MatrixGroups

/-- Exact range presentation of the EXISTING original A element, transported
through the proved subgroup equality. No generator, matrix, or group is
chosen independently. -/
def rangeAElement (w : ℝ) : (sourceHom w).range :=
  MulEquiv.subgroupCongr (twoParabolicSLGroup_eq_range w) (originalAElement w)

@[simp] theorem rangeAElement_val (w : ℝ) : (rangeAElement w:SL(2,ℝ))=parabolicA w := rfl

theorem primitive_subgroupCongr {Γ Δ : Subgroup SL(2,ℝ)} (h : Γ=Δ) (γ : Γ) :
    MulEquiv.subgroupCongr h γ∈primitiveParabolics Δ ↔ γ∈primitiveParabolics Γ := by
  cases h
  rfl

theorem rangeAElement_primitive (w : ℝ) (hw : 2<w) :
    rangeAElement w∈primitiveParabolics (sourceHom w).range :=
  (primitive_subgroupCongr (twoParabolicSLGroup_eq_range w) (originalAElement w)).mpr
    (originalA_primitive_parabolic w hw)

theorem rangeAElement_form (w : ℝ) (hw : 0<w) :
    inFrame (firstCuspFrame w) (rangeAElement w)=unipotent 1 := by
  rw [rangeAElement_val]
  exact firstCuspFrame_period_one w hw

/-- A transparent exact fixed-model trial goal. It is proved below, never
supplied as an ordinary interface/field or a desired family estimate. -/
def InitialBandTrial (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (P : SL(2,ℝ))
    (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1) (e E β ζ : ℝ) : Prop :=
  let A := actualCuspBand Γ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  ∃ (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A≠⊤),
    0<ActualPDE.surfaceArea Γ A ∧
    let h := normalizedObservationL2 Γ A hA hfin
    ‖h‖=1 ∧ ∃ (u v : ActualPDE.Surface Γ → ℂ)
      (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hv : MemLp v 2 (ActualPDE.surfaceArea Γ)),
      HasCompactSupport u ∧
      (∀ z,ActualPDE.positiveHyperbolicExpression Γ u z=v (OrbitSurface.projection Γ z)) ∧
      inner ℂ h (hu.2.toLp u)=1 ∧ inner ℂ (hu.2.toLp u) h=1 ∧
      ‖hv.toLp v-(β:ℂ) • hu.2.toLp u‖<ζ

/-- Exact same-subgroup-equality transport of all actual point/area/raw/PDE/L²
objects together. No same-genus or abstract isometry inference is used. -/
theorem InitialBandTrial_groupCongr {Γ Δ : Subgroup SL(2,ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (h : Γ=Δ) (γ : Γ) (P : SL(2,ℝ))
    (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (hf' : inFrame P (MulEquiv.subgroupCongr h γ)=unipotent 1 ∨
      inFrame P (MulEquiv.subgroupCongr h γ)=-unipotent 1) (e E β ζ : ℝ) :
    InitialBandTrial Γ γ P hf e E β ζ ↔
      InitialBandTrial Δ (MulEquiv.subgroupCongr h γ) P hf' e E β ζ := by
  cases h
  rfl

universe u v wH
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Task2.CriticalMoving.Next

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,wH} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- The existing actual first-cusp compact trial, on the EXACT range group
presentation used by the proved free-word marking. All point/area/PDE/L²
objects are transported together through a proved subgroup equality. -/
theorem source_range_first_cusp_initial_trial
    (D : ClassicalBorderedSlices W0) (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (ζ : ℝ) (hζ : 0<ζ) (s : Waist) :
    let w := 2*Real.cosh (s.val/4)
    let hw := source_waist_parameter_gt_two s.val s.property
    let _ := sourceSLGroup_discrete w hw
    let _ := sourceSLGroup_free w hw
    ∃ e E : ℝ,0<e ∧ e<E ∧ E<1/4 ∧ 2*Real.sinh E<1 ∧
      IsCompact (framedCompactBand (firstCuspFrame w) (cuspCutHeight 1 E) (cuspCutHeight 1 e)) ∧
      framedCompactBand (firstCuspFrame w) (cuspCutHeight 1 E) (cuspCutHeight 1 e) ⊆
        interior (CoreCover.coreDomain (sourcePSLHom w).range) ∧
      InitialBandTrial (sourceHom w).range (rangeAElement w) (firstCuspFrame w)
        (Or.inl (rangeAElement_form w (by linarith))) e E (modelEnergy s.val) ζ := by
  let w := 2*Real.cosh (s.val/4)
  have hw : 2<w := source_waist_parameter_gt_two s.val s.property
  let _ := sourceSLGroup_discrete w hw
  let _ := sourceSLGroup_free w hw
  let _ := twoParabolicSLGroup_discrete w hw
  let _ := twoParabolicSLGroup_free w hw
  obtain ⟨hβ,e,E,he,heE,hEq,hsmall,hK,hcore,hfin,hnorm,u,v,hu,hv,hcu,hdesc,hobs,hobsrev,hres⟩ :=
    source_first_cusp_observed_compact_trial D F hs ζ hζ s
  have hband := originalA_annulus_in_normalized_frame w hw e E he heE hEq
  have hOld : InitialBandTrial (twoParabolicSLGroup w) (originalAElement w) (firstCuspFrame w)
      (Or.inl (firstCuspFrame_period_one w (by linarith))) e E (modelEnergy s.val) ζ := by
    dsimp only [InitialBandTrial]
    rw [←hband]
    refine ⟨(actualClosedCuspAnnulus_closed _ _ e E).measurableSet,hfin,
      actualClosedCuspAnnulus_area_pos _ _ e E he heE hEq,hnorm,u,v,hu,hv,hcu,hdesc,hobs,hobsrev,?_⟩
    rw [←hβ]
    exact hres
  refine ⟨e,E,he,heE,hEq,hsmall,hK,hcore,?_⟩
  exact (InitialBandTrial_groupCongr (twoParabolicSLGroup_eq_range w) (originalAElement w)
    (firstCuspFrame w) (Or.inl (firstCuspFrame_period_one w (by linarith)))
    (Or.inl (rangeAElement_form w (by linarith))) e E (modelEnergy s.val) ζ).mp hOld

end WP.V5.Stage1.ObservedFamily
