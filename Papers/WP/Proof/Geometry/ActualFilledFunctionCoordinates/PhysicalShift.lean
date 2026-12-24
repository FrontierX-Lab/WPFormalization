import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole
import Papers.WP.Proof.Geometry.ActualCuspDiskFunction.Function

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledFunction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.PositiveCuspDisk
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.FilledCapWeight
open WP.V5.Local.ConformalWitness.CuspDiskFamily Set
open scoped UpperHalfPlane MatrixGroups

lemma physicalPoint_height_shift (Y V theta u:ℝ) :
    physicalPoint Y (theta,V-Y+u)=physicalPoint V (theta,u) := by
  unfold physicalPoint
  congr 1
  congr 1
  push_cast
  ring

/-- Exact cutoff/offset change in the SAME positive q coordinate. -/
lemma stock_normalized_exp (theta u:ℝ) :
    (capRadius:ℂ)*expPhysical (theta,uniformHeight fillCut-uniformHeight normInnerCut+u) =
      (fillRadius:ℂ)*expPhysical (theta,u) := by
  rw [expPhysical_eq,expPhysical_eq]
  have hR : capRadius*Real.exp (-2*Real.pi*(uniformHeight fillCut-uniformHeight normInnerCut+u))=
      fillRadius*Real.exp (-2*Real.pi*u) := by
    rw [show capRadius=Real.exp (-2*Real.pi*uniformHeight normInnerCut) from
      (physical_cut_radius normInnerCut normInnerCut_pos).symm,
      show fillRadius=Real.exp (-2*Real.pi*uniformHeight fillCut) from
        (physical_cut_radius fillCut fillCut_pos).symm,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  calc
    _ = ((capRadius*Real.exp (-2*Real.pi*(uniformHeight fillCut-uniformHeight normInnerCut+u)):ℝ):ℂ)*
        Complex.exp ((2*Real.pi*theta:ℝ)*Complex.I) := by push_cast;ring
    _ = _ := by rw [hR];push_cast;ring
end WP.V5.Spectral.FilledFunction
