import Papers.WP.Proof.Spectral.Joint.MeasurableCoreBand
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreActual
import Papers.WP.Proof.Spectral.Cusps.CuspBandFrame

/-! Evaluation of the cusp band functional on the actual dense graph samples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Task2.CriticalMoving.Joint

open WP.Geometry.HyperbolicModel WP.V5.Local WP.V5.Local.Representation TestPlane
open scoped UpperHalfPlane MatrixGroups

variable {Ω : Type*} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

/-- The measurable frame may reverse the orientation of the peripheral generator. -/
theorem measurable_sample_band (F : LiftedFamily group) (h : Measurable group)
    (C : ∀ X, Cusps.CuspAtlas (F.lift X).group) (j : ∀ X, Fin (C X).count)
    (c : Ω → PSL2) (hc : Measurable c)
    (hframe : ∀ X, c X * (QuotientGroup.mk (parabolicA 1) : PSL2) * (c X)⁻¹ =
        (QuotientGroup.mk ((C X).generator (j X) : SL(2, ℝ)) : PSL2) ∨
      c X * (QuotientGroup.mk (parabolicA 1) : PSL2) * (c X)⁻¹ =
        (QuotientGroup.mk ((C X).generator (j X) : SL(2, ℝ)) : PSL2)⁻¹)
    (i : ℕ) :
    Measurable (fun X =>
      Cusps.cuspBand (C X) (j X) ((liftedMeasurableCore F h).sample X i).1) := by
  let p := TopologicalSpace.denseSeq (Pair i.unpair.1) i.unpair.2
  convert measurable_period_band h F.lift p.val.1 p.property.1 c hc using 1
  funext X
  exact Cusps.cuspBand_apply (C X) (j X) (c X) (hframe X)
    (memLp_period (F.lift X).group p.val.1.continuous p.property.1)

end WP.V5.Task2.CriticalMoving.Joint
