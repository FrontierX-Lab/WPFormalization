import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedFrame

/-! Primitive parabolic classes and short pairs survive a simultaneous reversal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace WP.Geometry.HyperbolicGaps.Normal.BasedPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP Physical.Holonomy.Goldman.Periods.Filling
open ShortExit

namespace Mixed

variable {n : ℕ} {R : CofiniteSurfaceGroup} {Q : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation Q L)

local notation "Λ" => BorderedWP.markedImage ρ
local notation "Δ" => linearGroup Λ
local notation "C" => classicalLift (Deck Λ) (And.right (Subtype.property Λ))
local notation "SL₂" => SL(2, ℝ)

theorem inv_pr {a : Δ} (ha : a ∈ primitiveParabolics Δ) :
    a⁻¹ ∈ primitiveParabolics Δ := by
  refine ⟨by simp [ha.1],?_,primitive_inverse _ ha.2.2⟩
  rw [Subgroup.coe_inv,Axial.Uniqueness.trace_inv]
  exact ha.2.1

theorem conj_pr {a : Δ} (ha : a ∈ primitiveParabolics Δ) (b : Δ) :
    b * a * b⁻¹ ∈ primitiveParabolics Δ := by
  refine ⟨by simp [mul_inv_eq_one,ha.1],?_,primitive_conjugate _ _ ha.2.2⟩
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Axial.trace_conjugate]
  exact ha.2.1

theorem labelled_pr {i : Fin n} (hi : L i = 0) {a : Deck R.val}
    (h : pslConjugateOrInverse (Q.generator i) a) :
    lift ρ a ∈ primitiveParabolics Δ := by
  obtain ⟨b,hb|hb⟩ := h
  · rw [hb,map_mul,map_mul,map_inv]
    exact conj_pr ρ (peripheral ρ i hi) _
  rw [hb,map_mul,map_mul,map_inv,map_inv]
  exact conj_pr ρ (inv_pr ρ (peripheral ρ i hi)) _

open WP.V5.Local.CoreMarking (physicalLength_conjugate)

theorem reverse_short {a b : Deck R.val} (h : short ρ (b * a)) :
    short ρ (b⁻¹ * a⁻¹) := by
  have he : b⁻¹ * a⁻¹ = a * (b*a)⁻¹ * a⁻¹ := by group
  unfold short
  rw [he,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,length_inv]
  exact h

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
