import Papers.WP.Proof.Spectral.CriticalMatching.ModelCutObservation.CompleteModelCharts
import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.DeckBands
import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.FiniteCutAnnulusGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Stage1.ModelCutObservation
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.IsometricTransplant
open WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.CutCuspBands WP.V5.Stage1.CuspObservation
open scoped UpperHalfPlane MatrixGroups

/-- A constructed complete model marking transports the literal raw trial
and actual Laplacian companion to its SAME complete cut quotient. Neither
smoothness, target-domain membership nor an error bound is a target premise. -/
theorem complete_model_raw_trial (Γ H : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H)
    (hMP : MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area H))
    (P : SL(2,ℝ))
    (hΦ : ∀ w : ℍ,Φ (OrbitSurface.projection Γ w)=OrbitSurface.projection H (P • w))
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ)) (hc : HasCompactSupport u)
    (hd : ∀ x,ActualPDE.positiveHyperbolicExpression Γ u x=v (OrbitSurface.projection Γ x)) (β : ℝ) :
    let e := wholeModelMap Γ H Φ
    let f := transport e (fun x => u x.val)
    let g := transport e (fun x => v x.val)
    ∃ (hF : ActualPDE.IsSmoothSquareIntegrable H f) (hG : MemLp g 2 (ActualPDE.surfaceArea H)),
      HasCompactSupport f ∧
      (∀ x,ActualPDE.positiveHyperbolicExpression H f x=g (OrbitSurface.projection H x)) ∧
      (hF.2.toLp f,hG.toLp g)∈ActualOperator.closedDifferentialGraph H ∧
      ‖hG.toLp g-(β:ℂ) • hF.2.toLp f‖=‖hv.toLp v-(β:ℂ) • hu.2.toLp u‖ ∧
      tsupport f ⊆ Φ '' tsupport u := by
  dsimp only
  let e := wholeModelMap Γ H Φ
  obtain ⟨hF,hG,hcf,hdf,hgraph,_htrivial⟩ := actual_isometric_raw_transport Γ H isOpen_univ e
    (wholeModelMap_local_mobius Γ H Φ P hΦ) u v hu hc (subset_univ _) hd
  refine ⟨hF,hG,hcf,hdf,hgraph,?_,wholeModelMap_trial_support Γ H Φ u hc⟩
  exact actual_transported_residual_norm Γ H isOpen_univ isOpen_univ e
    (wholeModelMap_measurePreserving Γ H Φ hMP) u v β
    (fun x hx=>False.elim (hx (mem_univ x))) (fun x hx=>False.elim (hx (mem_univ x))) hu.2 hv hF.2 hG

/-- The cut quotient's SAME physical annulus has positive finite actual
area, and the source normalized observation is preserved exactly. All
measurability/finite-area certificates for that target annulus are supplied. -/
theorem complete_model_band_observation (Γ H : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]
    (Φ : OrbitSurface Γ ≃ₜ OrbitSurface H)
    (hMP : MeasurePreserving Φ (OrbitSurface.area Γ) (OrbitSurface.area H))
    (D : Γ ≃* H) (P : SL(2,ℝ))
    (hD : ∀ γ : Γ,(D γ : SL(2,ℝ))=P*γ*P⁻¹ ∨ (D γ : SL(2,ℝ))= -(P*γ*P⁻¹))
    (hΦ : ∀ w : ℍ,Φ (OrbitSurface.projection Γ w)=OrbitSurface.projection H (P • w))
    (γ : Γ) (hγ : γ∈primitiveParabolics Γ) (Q : SL(2,ℝ))
    (hf : inFrame Q γ=unipotent 1 ∨ inFrame Q γ=-unipotent 1)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4)
    (hA : MeasurableSet (actualCuspBand Γ γ Q 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)))
    (hfin : ActualPDE.surfaceArea Γ (actualCuspBand Γ γ Q 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e))≠⊤)
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hFu : MemLp (transport (wholeModelMap Γ H Φ) (fun x=>u x.val)) 2 (ActualPDE.surfaceArea H)) :
    let hf' := conjugate_period_one_frame Γ H D P hD γ Q hf
    let A' := actualCuspBand H (D γ) (P*Q) 1 hf' (cuspCutHeight 1 E) (cuspCutHeight 1 e)
    ∃ (hB : MeasurableSet A') (hfinB : ActualPDE.surfaceArea H A'≠⊤),
      D γ∈primitiveParabolics H ∧ 0<ActualPDE.surfaceArea H A' ∧
      Φ '' actualCuspBand Γ γ Q 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)=A' ∧
      inner ℂ (normalizedObservationL2 H A' hB hfinB)
        (hFu.toLp (transport (wholeModelMap Γ H Φ) (fun x=>u x.val)))=
          inner ℂ (normalizedObservationL2 Γ (actualCuspBand Γ γ Q 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)) hA hfin) (hu.toLp u) := by
  dsimp only
  let hf' := conjugate_period_one_frame Γ H D P hD γ Q hf
  have hδ := conjugate_primitive_period_one Γ H D γ hγ (P*Q) hf'
  have hgeom := primitive_band_actual_geometry H (D γ) hδ (P*Q) hf' e E he heE hE
  have himage := complete_model_band_image Γ H Φ P hΦ γ (D γ) Q hf hf' (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  have hset := (wholeModelMap_transportedSet Γ H Φ
    (actualCuspBand Γ γ Q 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e))).trans himage
  refine ⟨hgeom.1,hgeom.2.2.2,hδ,hgeom.2.2.1,himage,?_⟩
  rw [WP.V5.Stage1.MovingObservation.actual_observation_inner_eq_integral,
    WP.V5.Stage1.MovingObservation.actual_observation_inner_eq_integral]
  have hmeasure := transportedSet_measure isOpen_univ isOpen_univ (wholeModelMap Γ H Φ) _ _
    (wholeModelMap_measurePreserving Γ H Φ hMP) _ hA (subset_univ _)
  rw [hset] at hmeasure
  rw [hmeasure]
  have hint := setIntegral_transport isOpen_univ isOpen_univ (wholeModelMap Γ H Φ) _ _
    (wholeModelMap_measurePreserving Γ H Φ hMP) _ hA (subset_univ _) u
  rw [hset] at hint
  rw [hint]

end WP.V5.Stage1.ModelCutObservation
