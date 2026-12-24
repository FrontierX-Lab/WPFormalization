import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup
import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity
import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.Uniform
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.SourceRepetitions
import Mathlib.SetTheory.Cardinal.Free

/-! A FIXED countable word source for the literal infinite-area funnel group.
No s-dependent choice of a cyclic block code is asserted measurable. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Spectral.FunnelWaistBorel
open Set MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Stage1.PantsGeneratingPair
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups _root_.Topology

def wordMatrix (s : ℝ) (x : FreeGroup Bool) : SL(2,ℝ) :=
  sourceHom (2*Real.cosh (s/4)) x

def wordHom (s : Waist) : FreeGroup Bool→*actualFunnelGroup s where
  toFun x := ⟨wordMatrix s.val x,by
    change sourceHom (2*Real.cosh (s.val/4)) x∈
      Subgroup.closure {parabolicA (2*Real.cosh (s.val/4)),parabolicB (2*Real.cosh (s.val/4))}
    rw [←sourceHom_range]
    exact ⟨x,rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)

theorem wordHom_injective (s : Waist) : Function.Injective (wordHom s) := by
  intro x y h
  exact sourceHom_injective _ (source_waist_parameter_gt_two s.val s.property)
    (congrArg Subtype.val h)

theorem wordHom_surjective (s : Waist) : Function.Surjective (wordHom s) := by
  intro g
  have hg : g.val∈(sourceHom (2*Real.cosh (s.val/4))).range := by
    rw [sourceHom_range]
    exact g.property
  obtain ⟨x,hx⟩ := hg
  exact ⟨x,Subtype.ext hx⟩

def wordEquiv (s : Waist) : FreeGroup Bool≃*actualFunnelGroup s :=
  MulEquiv.ofBijective (wordHom s) ⟨wordHom_injective s,wordHom_surjective s⟩

theorem wordEquiv_val (s : Waist) (x : FreeGroup Bool) :
    (wordEquiv s x).val=wordMatrix s.val x := rfl

theorem sourceHom_parameter_continuous (x : FreeGroup Bool) :
    Continuous (fun w : ℝ => sourceHom w x) := by
  refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
  · change Continuous (fun _ : ℝ => (1:SL(2,ℝ)))
    exact continuous_const
  · intro b
    have hb : Continuous (fun w : ℝ => sourceGenerator w b) := by
      cases b
      · exact continuous_parabolicB
      · exact continuous_parabolicA
    exact hb.congr (fun w => (FreeGroup.lift_apply_of (f:=sourceGenerator w)).symm)
  · intro b hb
    exact hb.inv.congr (fun w => (map_inv (sourceHom w) (FreeGroup.of b)).symm)
  · intro x y hx hy
    exact (hx.mul hy).congr (fun w => (map_mul (sourceHom w) x y).symm)

theorem wordMatrix_continuous (x : FreeGroup Bool) : Continuous (fun s : ℝ => wordMatrix s x) :=
  (sourceHom_parameter_continuous x).comp (by fun_prop)

def wordLength (s : ℝ) (x : FreeGroup Bool) : ℝ :=
  WP.Geometry.HyperbolicModel.Axial.Classification.traceLength (wordMatrix s x)

theorem wordTrace_continuous (x : FreeGroup Bool) :
    Continuous (fun s : ℝ => Matrix.trace (wordMatrix s x).val) := by
  exact (continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp (wordMatrix_continuous x))))))

theorem wordLength_measurable (x : FreeGroup Bool) : Measurable (fun s : ℝ => wordLength s x) := by
  have ha := ((wordTrace_continuous x).abs.div_const 2).measurable
  change Measurable (fun s : ℝ => 2*Real.log
    (|Matrix.trace (wordMatrix s x).val|/2+
      Real.sqrt ((|Matrix.trace (wordMatrix s x).val|/2)^2-1)))
  exact measurable_const.mul (Real.measurable_log.comp
    (ha.add (((ha.pow_const 2).sub measurable_const).sqrt)))

end WP.V5.Spectral.FunnelWaistBorel
