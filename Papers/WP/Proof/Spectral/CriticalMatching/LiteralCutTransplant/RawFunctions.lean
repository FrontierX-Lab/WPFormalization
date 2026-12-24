import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.LocalDeckCharts
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ActualCoverArea
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ActualTrialTransport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.LiteralCutTransplant
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups

/-- Raw compact C∞ functions are transplanted by the SAME actual complete
cut covering. Actual target smoothness, L², PDE companion, closed-graph
membership and EXACT residual norm are proved. No target operator/error,
local-chart or actual-area property is assumed as an interface field. -/
theorem literal_cut_raw_trial_transport (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U)
    (u v : ActualPDE.Surface (FiniteCut.pieceGroup Δ F z) → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable (FiniteCut.pieceGroup Δ F z) u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea (FiniteCut.pieceGroup Δ F z)))
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ U)
    (hd : ∀ x,ActualPDE.positiveHyperbolicExpression (FiniteCut.pieceGroup Δ F z) u x=
      v (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) x)) (β : ℝ) :
    let e := cutCoverHomeomorph Δ F z U hU hinj
    let f := transport e (fun x => u x.val)
    let g := transport e (fun x => v x.val)
    ∃ (hF : ActualPDE.IsSmoothSquareIntegrable Δ f) (hG : MemLp g 2 (ActualPDE.surfaceArea Δ)),
      HasCompactSupport f ∧
      (∀ x,ActualPDE.positiveHyperbolicExpression Δ f x=g (OrbitSurface.projection Δ x)) ∧
      (hF.2.toLp f,hG.toLp g)∈ActualOperator.closedDifferentialGraph Δ ∧
      ‖hG.toLp g-(β:ℂ) • hF.2.toLp f‖=‖hv.toLp v-(β:ℂ) • hu.2.toLp u‖ ∧
      tsupport f ⊆ FiniteCut.ambientMap Δ F z '' U := by
  dsimp only
  let e := cutCoverHomeomorph Δ F z U hU hinj
  have hV := cutCoverHomeomorph_target_open Δ F z U hU
  obtain ⟨hF,hG,hcf,hdg,hpair,hsf⟩ := actual_isometric_raw_transport
    (FiniteCut.pieceGroup Δ F z) Δ hV e (cutCoverHomeomorph_local_mobius Δ F z U hU hinj) u v hu hc hs hd
  refine ⟨hF,hG,hcf,hdg,hpair,?_,hsf⟩
  apply actual_transported_residual_norm (FiniteCut.pieceGroup Δ F z) Δ hU hV e
    (cutCoverHomeomorph_measurePreserving Δ F z U hU hinj) u v β _ _ hu.2 hv hF.2 hG
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hx (hs (actual_companion_tsupport_subset (FiniteCut.pieceGroup Δ F z) u v hd h)))

end WP.V5.Stage1.LiteralCutTransplant
