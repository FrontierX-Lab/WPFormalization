import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakNormals

/-! The transverse cutoff differentiates only in short length directions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => markedReferenceDeckEquiv ρ
local notation "Γ" => linearGroup (Y)


open WP.Geometry.HyperbolicMargulis Axial.PrimitiveRoots FreeLoops

open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.MarkedPantsFamilyProposal
open BorderedWP.TraceCoordinates WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
variable {g : ℕ}
local notation "X₀" => BorderedWP.MarkedRepresentation P 0


open WP.V5.Local.CoreMarking WP.V5.Local.ConformalWitness.ScreenedFiniteCap
namespace Outside

local notation "C₀" => BorderedWP.MarkedClass P 0
local notation "U₀" => BorderedWP.Moduli P 0
variable {i j : Fin n}

open Physical.Weak Physical.Holonomy
variable {d : ℕ} {x : RealModel d} {m : RealModel d → BorderedWP.MarkedClass P 0}
  {s : ℝ}

theorem avoid_span (D : ReferencePants R₀ P g) (i j : Fin n)
    (hs : 0 < s) (ht : s ≤ 1 / 4) (hm : Represented m x)
    (U : Set (RealModel d →L[ℝ] ℝ))
    (h : ∀ w : curves P i j, s < distance (m x) w.val → distance (m x) w.val < 2 * s →
      fderiv ℝ (fun y => distance (m y) w.val) x ∈ U) :
    fderiv ℝ (fun y => avoid i j (rise s) (BorderedWP.forgetMarking P 0 (m y))) x ∈
      Submodule.span ℝ U := by
  obtain ⟨T,hT⟩ := local_product D i j (m x)
  let L (w : curves P i j) (y) := distance (m y) w.val
  have he : (fun y => avoid i j (rise s) (BorderedWP.forgetMarking P 0 (m y))) =ᶠ[𝓝 x]
      (fun y => ∏ w ∈ T, rise s (L w y)) :=
    (hm.continuous.eventually hT).mono fun _ hy => hy.2 s hs ht
  rw [he.fderiv_eq]
  apply normals_of_product
  · exact fun w _ => ((rise_smooth s).contDiffAt.comp x
      (distance_regular hm w)).differentiableAt one_ne_zero
  intro w _
  have hd : DifferentiableAt ℝ (L w) x := (distance_regular hm w).differentiableAt one_ne_zero
  have hf := (rise_smooth s).differentiable one_ne_zero (L w x)
  have hg : HasFDerivAt (fun y => rise s (L w y))
      (deriv (rise s) (L w x) • fderiv ℝ (L w) x) x := by
    convert! hf.hasDerivAt.hasFDerivAt.comp x hd.hasFDerivAt using 1
    ext v
    simp [mul_comm]
  rw [hg.fderiv]
  rcases le_or_gt (L w x) s with hlo|hlo
  · rw [rise_first hs hlo, zero_smul]
    exact Submodule.zero_mem _
  rcases le_or_gt (2 * s) (L w x) with hhi|hhi
  · rw [rise_last hs hhi,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h w hlo hhi))

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
