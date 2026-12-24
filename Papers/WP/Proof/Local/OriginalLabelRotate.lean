import Papers.WP.Proof.Local.OriginalLabelLoop
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeRerootLaw

/-! Continuous simultaneous rotation, with the original values on rooted lifetimes and loops. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape

open private continuousPhysicalReroot continuous_continuousPhysicalReroot
  continuousPhysicalReroot_eq from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalLifetimeRerootWeak

def labelTurn (r : I) (f : C(I, ℝ)) : C(I, ℝ) :=
  ⟨turnRead r f,continuous_turnRead.comp ((continuous_const (y := (r,f))).prodMk continuous_id)⟩

theorem continuous_labelTurn : Continuous (fun z : I × C(I, ℝ) => labelTurn z.1 z.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_turnRead

def heightTurn (r : I) (e : C(I, ℝ)) : C(I, ℝ) :=
  physicalScale (continuousPhysicalReroot (r,radialScale e))

theorem heightTurn_eq (r : I) (e : C(I, ℝ)) (h : radialScale e ∈ rootedUnitContourLifetimes) :
    heightTurn r e = physicalReroot r e := by
  unfold heightTurn physicalReroot
  rw [continuousPhysicalReroot_eq r _ h]

def pairTurn (z : I × C(I, ℝ) × C(I, ℝ)) : C(I, ℝ) × C(I, ℝ) :=
  (heightTurn z.1 z.2.1, labelTurn z.1 z.2.2)

theorem continuous_pairTurn : Continuous pairTurn :=
  (continuous_physicalScale.comp (continuous_continuousPhysicalReroot.comp
    (continuous_fst.prodMk (continuous_radialScale.comp
      (continuous_fst.comp continuous_snd))))).prodMk
      (continuous_labelTurn.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem labelTurn_recode (r : I) (f : C(ℝ, ℝ)) (h : f 1 = f 0) (c : ℝ) :
    labelTurn r (c • f.restrict (Icc (0 : ℝ) 1)) =
      c • (recodeUnitContourLabels r f).restrict (Icc (0 : ℝ) 1) := by
  ext s
  change c * f ↑(finiteContourRotate r s) - _ * (c * f 1 - c * f 0) -
    (c * f r - _ * (c * f 1 - c * f 0)) = c * recodeUnitContourLabels r f s
  rw [recodeUnitContourLabels_apply_mem r s f h,rotatedUnitContourLabels_apply,h]
  change _ = c * (f ↑(finiteContourRotate r s) - f r)
  ring

end WP.V5.Brownian.BC.SelectedChildJoint
