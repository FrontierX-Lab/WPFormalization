import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.PhysicalLocalFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ObservedFamily
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.FunnelSmoothFamily WP.V5.Local
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

/-- The literal source observed-trial conclusion at one actual positive
physical waist and one geometric budget. It is a transparent goal proved
from actual sources below, never a field of an ordinary interface. -/
def ActualObservedTrial (s : Waist) (ζ T : ℝ) : Prop :=
  let w := 2*Real.cosh (s.val/4)
  let Γ := (sourceHom w).range
  let hw := source_waist_parameter_gt_two s.val s.property
  let _ := sourceSLGroup_discrete w hw
  let _ := sourceSLGroup_free w hw
  ∃ e E : ℝ,0<e ∧ e<E ∧ E<1/4 ∧ 2*Real.sinh E<1 ∧
    let A := actualCuspBand Γ (rangeAElement w) (firstCuspFrame w) 1
      (Or.inl (rangeAElement_form w (by linarith))) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
    ∃ (f g : ActualPDE.Surface Γ → ℂ)
      (hF : ActualPDE.IsSmoothSquareIntegrable Γ f) (hG : MemLp g 2 (ActualPDE.surfaceArea Γ))
      (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A≠⊤),
      HasCompactSupport f ∧
      (∀ z,ActualPDE.positiveHyperbolicExpression Γ f z=g (OrbitSurface.projection Γ z)) ∧
      (hF.2.toLp f,hG.toLp g)∈ActualOperator.closedDifferentialGraph Γ ∧
      A ⊆ OrbitSurface.projection Γ '' CoreCover.coreDomain (sourcePSLHom w).range ∧
      0<ActualPDE.surfaceArea Γ A ∧ ‖normalizedObservationL2 Γ A hA hfin‖=1 ∧
      inner ℂ (normalizedObservationL2 Γ A hA hfin) (hF.2.toLp f)=1 ∧
      inner ℂ (hF.2.toLp f) (normalizedObservationL2 Γ A hA hfin)=1 ∧
      ‖hG.toLp g-(modelEnergy s.val:ℂ) • hF.2.toLp f‖<ζ ∧
      ∀ p∈tsupport f ∪ A,
        Metric.infDist p (OrbitSurface.projection Γ '' CoreCover.coreDomain (sourcePSLHom w).range)≤T ∧
        ∀ z : ℍ,OrbitSurface.projection Γ z=p →
          ∀ γ : Γ,γ≠1 → ∀ (P : SL(2,ℝ)) (q : ℝ),q≠0 →
            (inFrame P γ=unipotent q ∨ inFrame P γ=-unipotent q) →
              Real.log ((P⁻¹ • z).im/|q|)≤T

theorem actual_observed_trial_mono (s : Waist) (ζ T U : ℝ) (hTU : T≤U)
    (h : ActualObservedTrial s ζ T) : ActualObservedTrial s ζ U := by
  obtain ⟨e,E,he,heE,hE,hsmall,f,g,hF,hG,hA,hfin,hcf,hd,hgraph,hcore,harea,hnorm,hobs,hobs',hres,hbudget⟩ := h
  refine ⟨e,E,he,heE,hE,hsmall,f,g,hF,hG,hA,hfin,hcf,hd,hgraph,hcore,harea,hnorm,hobs,hobs',hres,?_⟩
  intro p hp
  obtain ⟨hcore',hcusp⟩ := hbudget p hp
  exact ⟨hcore'.trans hTU,fun z hz γ hγ P q hq hf => (hcusp z hz γ hγ P q hq hf).trans hTU⟩

/-- The proved local actual family yields an actual trial at every point
inside its genuine accuracy neighborhood, retaining exactly the SAME budget. -/
theorem actual_observed_family_pointwise {J : Set ℝ} (hpos : J ⊆ Ioi 0)
    [∀ s : J,DiscreteTopology (sourceHom (2*Real.cosh (s.val/4))).range]
    [∀ s : J,IsCancelSMul (sourceHom (2*Real.cosh (s.val/4))).range ℍ]
    (s₀ : J) (ζ : ℝ) (h : ActualObservedFamily (J := J) s₀ ζ) :
    ∃ δ T : ℝ,0<δ ∧ 0<T ∧
      ∀ s : J,|s.val-s₀.val|<δ → ActualObservedTrial ⟨s.val,hpos s.property⟩ ζ T := by
  obtain ⟨e,E,he,heE,hE,hsmall,f,g,hF,hG,hA,hfin,hstate,δ,T,hδ,hT,hnear,hbudget⟩ := h
  refine ⟨δ,T,hδ,hT,?_⟩
  intro s hs
  obtain ⟨hobs,hobs',hres⟩ := hnear s hs
  obtain ⟨hcf,hd,hgraph,hcore,harea,hnorm⟩ := hstate s
  exact ⟨e,E,he,heE,hE,hsmall,f s,g s,hF s,hG s,hA s,hfin s,hcf,hd,hgraph,hcore,harea,hnorm,
    hobs,hobs',hres,hbudget s⟩

end WP.V5.Stage1.ObservedFamily
