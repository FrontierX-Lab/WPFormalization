import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSurfaceFunctional
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuffStokes

/-! Contraction with a physical turn computes the signed cuff derivative. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


theorem pairing_turn_left (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, Peripheral P b) (w : V) :
    pairingLeft R (u x) (velocity hu w) (peripheral_ends hu w R hp).choose
      (Goldman.tangent F (u x) j) = -fderiv ℝ (cuff D j ∘ (Z₀)) x w := by
  obtain ⟨Y, hY⟩ := turn_ends F (u x) j R hp
  obtain ⟨A, _, hA⟩ := hu.axis F j
  have hc := velocity_cocycle hu w
  have hX := (peripheral_ends hu w R hp).choose_spec
  have h₀ : Goldman.tangent F (u x) j + cob (u x) 0 = Goldman.tangent F (u x) j := by
    have h : cob (u x) 0 = 0 := by ext g; simp [cob]
    rw [h,add_zero]
  have h := contraction F R hc hX _ hA.self_of_nhds 0 (Y := Y) (by rw [h₀]; exact hY)
  rw [h₀, velocity_cuff F hu w _ _ hA.self_of_nhds] at h
  exact (relative_skew R (tangent_cocycle F _ _) hc hY hX).trans (congrArg Neg.neg h)

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
