import Papers.WP.Proof.Spectral.ActualFilledWeakArray.Whole
import Papers.WP.Proof.Geometry.ActualFilledLocalH1.RealParts

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.GeneralNormalH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.FilledLocalH1
open WP.V5.Spectral.FilledWeakArray WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.NormalWeakH1
open WP.V5.Spectral.WeakLinear WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

lemma real_array_component (root:FilledPoint C.lift.group)(D:ℕ→Plane→ℂ)(p:FilledPoint C.lift.group):
 weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization
   (fun i z=>(D i z).re) p=(arrayComponent C D p).re:=by
 exact (Complex.div_ofReal_re _ _).symm

lemma imag_array_component (root:FilledPoint C.lift.group)(D:ℕ→Plane→ℂ)(p:FilledPoint C.lift.group):
 weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization
   (fun i z=>(D i z).im) p=(arrayComponent C D p).im:=by
 exact (Complex.div_ofReal_im _ _).symm

/-- The actual complex weak data give the SOLE existing normal real H1
predicate on the SAME sourceGeometry, without any smoothness of raw f. -/
theorem real_normal_h1_of_array_data
 (root:FilledPoint C.lift.group)(f:ActualPDE.Surface C.lift.group→ℂ)(DX DY:ℕ→Plane→ℂ)
 (hM:MemLp (extendFunction C f) 2 (filledModifiedMeasure C))
 (hX:MemLp (arrayComponent C DX) 2 (filledModifiedMeasure C))
 (hY:MemLp (arrayComponent C DY) 2 (filledModifiedMeasure C))
 (hL:∀i:ℕ,
   let U:=preferredDomain C (chartBase C i)
   let F:=preferredFunction C (chartBase C i) f
   (∀K:Set Plane,IsCompact K→K⊆U→
     MemLp F 2 (volume.restrict K) ∧MemLp (DX i) 2 (volume.restrict K) ∧
       MemLp (DY i) 2 (volume.restrict K)) ∧WeakGradientOn U F (DX i) (DY i)):
 HasWeakH1Gradient (sourcePointed C root) (sourceGeometry C root).toConformalRealization
   (fun p=>(extendFunction C f p).re) (fun i z=>(DX i z).re) (fun i z=>(DY i z).re):=by
 rw [←actual_weight_area_eq_modified_measure C] at hM hX hY
 refine ⟨hM.re,?_,?_,?_⟩
 · have he:=funext (real_array_component C root DX)
   rw [he]
   exact hX.re
 · have he:=funext (real_array_component C root DY)
   rw [he]
   exact hY.re
 · intro i
   refine ⟨fun K hK hKU=>((hL i).1 K hK hKU).1.re,
     fun K hK hKU=>((hL i).1 K hK hKU).2.1.re,
     fun K hK hKU=>((hL i).1 K hK hKU).2.2.re,?_⟩
   exact weak_real_part (preferredDomain_open C _) (hL i).2

/-- Imaginary components use the SAME charts, derivative arrays and
measure, with the original complex weak relation. -/
theorem imag_normal_h1_of_array_data
 (root:FilledPoint C.lift.group)(f:ActualPDE.Surface C.lift.group→ℂ)(DX DY:ℕ→Plane→ℂ)
 (hM:MemLp (extendFunction C f) 2 (filledModifiedMeasure C))
 (hX:MemLp (arrayComponent C DX) 2 (filledModifiedMeasure C))
 (hY:MemLp (arrayComponent C DY) 2 (filledModifiedMeasure C))
 (hL:∀i:ℕ,
   let U:=preferredDomain C (chartBase C i)
   let F:=preferredFunction C (chartBase C i) f
   (∀K:Set Plane,IsCompact K→K⊆U→
     MemLp F 2 (volume.restrict K) ∧MemLp (DX i) 2 (volume.restrict K) ∧
       MemLp (DY i) 2 (volume.restrict K)) ∧WeakGradientOn U F (DX i) (DY i)):
 HasWeakH1Gradient (sourcePointed C root) (sourceGeometry C root).toConformalRealization
   (fun p=>(extendFunction C f p).im) (fun i z=>(DX i z).im) (fun i z=>(DY i z).im):=by
 rw [←actual_weight_area_eq_modified_measure C] at hM hX hY
 refine ⟨hM.im,?_,?_,?_⟩
 · have he:=funext (imag_array_component C root DX)
   rw [he]
   exact hX.im
 · have he:=funext (imag_array_component C root DY)
   rw [he]
   exact hY.im
 · intro i
   refine ⟨fun K hK hKU=>((hL i).1 K hK hKU).1.im,
     fun K hK hKU=>((hL i).1 K hK hKU).2.1.im,
     fun K hK hKU=>((hL i).1 K hK hKU).2.2.im,?_⟩
   exact weak_imag_part (preferredDomain_open C _) (hL i).2

end WP.V5.Spectral.GeneralNormalH1
