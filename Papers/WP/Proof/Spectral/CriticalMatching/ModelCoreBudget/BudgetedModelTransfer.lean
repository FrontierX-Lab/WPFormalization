import Papers.WP.Proof.Spectral.CriticalMatching.ModelCoreBudget.BudgetedCutTrialGoal
import Papers.WP.Proof.Spectral.CriticalMatching.ModelCoreBudget.ConjugateHeight
import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.PointwiseObservedTrial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.ModelCoreBudget
open Set MeasureTheory WP.V5.Local
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.ModelCutObservation
open WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.ObservedFamily WP.V5.Stage1.LocalTrialTransport
open WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.CuspObservation WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups

/-- The actual model marking transfers the SAME observed trial and retains
its full geometric budget. Core identity and isometry are proved by the
actual reference-carrier caller, rather than ordinary conclusion fields. -/
theorem budgeted_physical_model_transfer (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (s0 : Waist)
    [DiscreteTopology (sourceHom (2*Real.cosh (s0.val/4))).range]
    [IsCancelSMul (sourceHom (2*Real.cosh (s0.val/4))).range ℍ]
    (Φ : OrbitSurface (sourceHom (2*Real.cosh (s0.val/4))).range ≃ₜ OrbitSurface (FiniteCut.pieceGroup Δ F z))
    (hMP : MeasurePreserving Φ (OrbitSurface.area (sourceHom (2*Real.cosh (s0.val/4))).range)
      (OrbitSurface.area (FiniteCut.pieceGroup Δ F z)))
    (ED : (sourceHom (2*Real.cosh (s0.val/4))).range ≃* FiniteCut.pieceGroup Δ F z) (A : SL(2,ℝ))
    (hED : ∀ γ : (sourceHom (2*Real.cosh (s0.val/4))).range,
      (ED γ : SL(2,ℝ))=A*γ*A⁻¹ ∨ (ED γ : SL(2,ℝ))= -(A*γ*A⁻¹))
    (hΦ : ∀ w : ℍ,Φ (OrbitSurface.projection (sourceHom (2*Real.cosh (s0.val/4))).range w)=
      OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) (A • w))
    (hIso : Isometry Φ)
    (hCore : Φ '' (OrbitSurface.projection (sourceHom (2*Real.cosh (s0.val/4))).range ''
      CoreCover.coreDomain (sourcePSLHom (2*Real.cosh (s0.val/4))).range)=
        OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) '' FiniteCut.pieceDomain Δ F z)
    (ζ T : ℝ) (hTrial : ActualObservedTrial s0 ζ T) :
    ActualBudgetedCutTrial Δ F z (modelEnergy s0.val) ζ T := by
  let w := 2*Real.cosh (s0.val/4)
  have hw : 2<w := source_waist_parameter_gt_two s0.val s0.property
  obtain ⟨e,E,he,heE,hE,_hsmall,u,v,hu,hv,hA,hfin,hcu,hdu,_hgraph,hcore,_hpos,_hnorm,hobs,_hobs',hres,hbudget⟩ := hTrial
  let γ := rangeAElement w
  let Q := firstCuspFrame w
  let hf : inFrame Q γ=unipotent 1 ∨ inFrame Q γ=-unipotent 1 := Or.inl (rangeAElement_form w (by linarith : (0:ℝ)<w))
  have hγ := rangeAElement_primitive w hw
  have hRaw := complete_model_raw_trial (sourceHom w).range _ Φ hMP A hΦ
    u v hu hv hcu hdu (modelEnergy s0.val)
  let hF := hRaw.choose
  let hG := hRaw.choose_spec.choose
  have hState := hRaw.choose_spec.choose_spec
  have hcf := hState.1
  have hdg := hState.2.1
  have hpair := hState.2.2.1
  have hnormeq := hState.2.2.2.1
  obtain ⟨hB,hfinB,hδ,harea,himage,hObsEq⟩ := complete_model_band_observation (sourceHom w).range _ Φ hMP ED A hED hΦ
    γ hγ Q hf e E he heE hE hA hfin u hu.2 hF.2
  refine ⟨ED γ,hδ,A*Q,conjugate_period_one_frame (sourceHom w).range _ ED A hED γ Q hf,e,E,he,heE,hE,
    transport (wholeModelMap (sourceHom w).range _ Φ) (fun x=>u x.val),
    transport (wholeModelMap (sourceHom w).range _ Φ) (fun x=>v x.val),hF,hG,hB,hfinB,hcf,hdg,hpair,harea,?_,?_,?_,?_⟩
  · exact hObsEq.trans hobs
  · exact hnormeq.trans_lt hres
  · rw [←himage,←hCore]
    exact image_mono hcore
  · intro p hp
    have hpImage : p∈Φ '' (tsupport u ∪ actualCuspBand (sourceHom w).range γ Q 1 hf
        (cuspCutHeight 1 E) (cuspCutHeight 1 e)) := by
      rcases hp with hp|hp
      · exact image_mono subset_union_left (hState.2.2.2.2 hp)
      · exact image_mono subset_union_right (himage.symm.subset hp)
    obtain ⟨x,hx,rfl⟩ := hpImage
    obtain ⟨hdist,hheight⟩ := hbudget x hx
    refine ⟨?_,full_normalized_height_transport (sourceHom w).range _ Φ ED A hED hΦ x T hheight⟩
    rw [←hCore,Metric.infDist_image hIso]
    exact hdist

end WP.V5.Stage1.ModelCoreBudget
