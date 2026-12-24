import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointPermute
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCentre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeRechart

/-! Uniformizing a permuted curve in the corresponding physical representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

namespace Drop.Genus

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀
local notation "J₀" => SmoothCurves.rotation d₀
variable {i : Index (families h)} {x : RealModel (WP.dimension g n)}

open Surface Forget.Fibre Forget.Fibre.System Relative
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Mₙ" => actualGeometricMarkingGroup (Pₙ)
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0 (Mₙ)
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Filling.Developing.Mirror

open WP.Geometry.Prestable

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {τ : Equiv.Perm (Fin n)}

theorem joint_forward (pLift : PeripheralRelabelling (Pₙ) τ)
    (k : Fin n) :
    IsConj ((Pₙ).generator (τ k)) (pLift.deck ((Pₙ).generator k)) := by
  have hp := actualWPPeripheral_positive g n h
  exact forward_conjugacy (pLift.peripheral k) (hp _)
    (no_negative_image (Pₙ) pLift.lift pLift.lift_isotopy (fun a => (pLift.deck a : PSL2))
      pLift.lift_equivariant _ (hp k))

variable {Y Z : StableMarkedCurveFamily ground g n}
    [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
local instance : Smooth (relabelStableFamily Y τ).prestable.projection :=
  inferInstanceAs (Smooth Y.prestable.projection)

theorem joint_uniformized (pLift : PeripheralRelabelling (Pₙ) τ)
    {ρ : Raw} (hu : UniformizedBy h Y ρ) :
    UniformizedBy h (relabelStableFamily Y τ) (pLift.move (Pₙ) 0 ρ) := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨e,he⟩ := Filling.joint_filling ρ pLift (joint_forward pLift)
  refine ⟨((Variation.jointPermute h Y τ).symm.trans f).trans e,fun j => ?_⟩
  change e (f ((Variation.jointPermute h Y τ).symm (Surface.marked h j))) = _
  rw [Variation.joint_permute_mark,hf,he]

theorem joint_moduli (pLift : PeripheralRelabelling (Pₙ) τ)
    (a : relabelStableFamily Y τ ⟶ Z)
    {ρ σ : Raw} (hu : UniformizedBy h Y ρ) (hv : UniformizedBy h Z σ) :
    toModuli (pLift.move (Pₙ) 0 ρ) = toModuli σ :=
  UniformizedBy.arrow h a _ _ (joint_uniformized pLift hu) hv

theorem joint_moment (a : relabelStableFamily Y τ ⟶ Z)
    {ρ σ : Raw} (hu : UniformizedBy h Y ρ) (hv : UniformizedBy h Z σ) (b c : Fin n) :
    pairMoment b c (toModuli σ) = pairMoment (τ b) (τ c) (toModuli ρ) := by
  obtain ⟨s⟩ := nonempty_peripheralRelabelling (Pₙ) τ
  rw [← joint_moduli s a hu hv]
  exact pair_relabel s 0 b c (toModuli ρ)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
