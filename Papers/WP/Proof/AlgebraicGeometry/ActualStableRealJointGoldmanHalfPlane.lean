import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFan

/-! Smooth simplices for the actual marked action on the upper half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


open scoped UpperHalfPlane

def half : Set ℂ := {z | 0 < z.im}

theorem half_convex : Convex ℝ half :=
  convex_halfSpace_gt Complex.imLm.isLinear 0

theorem half_open : IsOpen half := isOpen_lt continuous_const Complex.continuous_im

def mobius (a : PSL2) (z : ℂ) : ℂ :=
  if h : 0 < z.im then ↑(a • (⟨z,h⟩ : ℍ)) else 0

theorem mobius_apply (a : PSL2) (z : ℍ) : mobius a z = ↑(a • z) := by
  unfold mobius
  split
  · rfl
  next h => exact False.elim (h z.im_pos)

theorem mobius_mem (a : PSL2) : MapsTo (mobius a) half half := by
  intro z hz
  let w : ℍ := ⟨z,hz⟩
  change mobius a w ∈ half
  rw [mobius_apply]
  exact (a • w).im_pos

theorem mobius_smooth (a : PSL2) : ContDiffOn ℝ ∞ (mobius a) half := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hM : 0 < (Matrix.GeneralLinearGroup.det M : ℝ) := by
    simp [M]
  have hn : ContDiff ℂ ∞ (UpperHalfPlane.num M) := by
    unfold UpperHalfPlane.num
    fun_prop
  have hd : ContDiff ℂ ∞ (UpperHalfPlane.denom M) := by
    unfold UpperHalfPlane.denom
    fun_prop
  apply ContDiffOn.congr (f := UpperHalfPlane.num M / UpperHalfPlane.denom M)
  · exact fun z hz => ((hn.contDiffAt.div hd.contDiffAt
      (UpperHalfPlane.denom_ne_zero M (⟨z,hz⟩ : ℍ))).restrict_scalars ℝ).contDiffWithinAt
  intro z hz
  let w : ℍ := ⟨z,hz⟩
  change mobius (QuotientGroup.mk A) w = _
  rw [mobius_apply,WP.V5.Local.Representation.mk_smul]
  exact UpperHalfPlane.coe_smul_of_det_pos hM w

def deckMap (ρ : Raw) (a : Word) := mobius (ρ.val.hom a)

theorem marked_regions (ρ : Raw) (o : ℍ) :
    Regions half o (deckMap ρ) (chord o (deckMap ρ)) (fan o (deckMap ρ)) := by
  apply fan_regions half_convex half_open o.im_pos (fun _ => mobius_mem _)
    (fun _ => mobius_smooth _)
  intro a b
  rw [map_mul,mobius_apply,mobius_apply,mobius_apply,mul_smul]
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
