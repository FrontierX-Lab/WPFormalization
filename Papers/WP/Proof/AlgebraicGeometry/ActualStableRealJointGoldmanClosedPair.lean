import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedValue

/-! A paired edge contribution is the difference in a common frame. -/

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


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
variable {R : CofiniteSurfaceGroup}
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


theorem OnRegion.inverse {U : Set ℍ} {z : Word → ℝ} (h : OnRegion f U z)
    (x : Word) (hx : x • U = U) :
    z x + z x⁻¹ = f x x⁻¹ + f 1 1 := by
  have he := h x x⁻¹ hx (inv_smul_eq_iff.mpr hx.symm)
  have h₁ := h 1 1 (one_smul _ _) (one_smul _ _)
  rw [mul_inv_cancel] at he
  rw [one_mul] at h₁
  linarith

variable (Z : Set ℍ → Deck R.val → ℝ)

def halfValue (U : Set ℍ) (d b : Word) := Z U (d * b * d⁻¹) + shiftTerm f d b

def pairValue (U V : Set ℍ) (d e b : Word) :=
  halfValue f Z U d b + halfValue f Z V e b⁻¹ - (f b b⁻¹ + f 1 1)

include hf in
theorem half_in_frame {U : Set ℍ} (d b u : Word) (h : Regional f U Z)
    (hd : (d * b * d⁻¹) • U = U) :
    halfValue f Z U d b =
      Z ((u * d⁻¹) • U) (u * b * u⁻¹) + shiftTerm f u b := by
  have he := h.2 (u * d⁻¹) _ hd
  rw [show u * d⁻¹ * (d * b * d⁻¹) * (u * d⁻¹)⁻¹ = u * b * u⁻¹ by group] at he
  have hu := shift_mul f hf (u * d⁻¹) d b
  rw [inv_mul_cancel_right] at hu
  unfold halfValue
  linarith

include hf in
theorem pair_in_frame {U V : Set ℍ} (d e b u : Word)
    (h : Regional f U Z) (k : Regional f V Z)
    (hd : (d * b * d⁻¹) • U = U) (he : (e * b⁻¹ * e⁻¹) • V = V) :
    pairValue f Z U V d e b =
      Z ((u * d⁻¹) • U) (u * b * u⁻¹) - Z ((u * e⁻¹) • V) (u * b * u⁻¹) := by
  have ht : (e * b * e⁻¹) • V = V := by
    have h' := inv_smul_eq_iff.mpr he.symm
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using h'
  have hi := OnRegion.inverse f k.1 _ ht
  rw [show (e * b * e⁻¹)⁻¹ = e * b⁻¹ * e⁻¹ by group] at hi
  have hu := shift_inverse f hf e b
  have hn := half_in_frame f hf Z e b u k ht
  unfold pairValue
  rw [half_in_frame f hf Z d b u h hd]
  unfold halfValue at hn ⊢
  linarith only [hi,hu,hn]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
