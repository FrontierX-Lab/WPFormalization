import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreCusp

/-! Both physical sides induce positive peripheral factors in the ordered cuff relation. -/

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

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP.TraceCoordinates

local notation "SL₂" => SL(2, ℝ)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "dT" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "ax" => WP.Geometry.HyperbolicModel.Axial.axis

variable {Γ : SurfaceGroup} {w : PSLAxis Γ} (D₁ : CutSides w)

open WP.V5.Local.ConformalWitness.CuspDiskFamily

def ForwardEnd (P : PeripheralSystem G.val n) (u : Word) :=
  ∃ i : Fin n, IsConj (P.generator i) u

theorem forward_or_negative (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    {u : Word} (hu : Peripheral P u) : ForwardEnd P u ∨ PositiveParabolicPSL (u : PSL2)⁻¹ := by
  obtain ⟨i, d, hd | hd⟩ := hu
  · exact Or.inl ⟨i, isConj_iff.mpr ⟨d, hd.symm⟩⟩
  refine Or.inr ((hP i).trans (isConj_iff.mpr ⟨d, ?_⟩))
  rw [hd, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]
  group

theorem other_factor {a b : Word} (hp : Peripheral P a) :
    IsParabolicPSL ((b : PSL2)⁻¹ * ((a * b : Word) : PSL2)) := by
  simpa [mul_assoc] using
    (isParabolicPSL_conjugate_iff (b : PSL2)⁻¹ _).mpr (peripheral_cusp hp)

variable {a : PSLAxis G.val} (S : CutSides a)

theorem positive_on_left (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    {u : Word} (hu : u ∈ componentStabilizer a S.left) (hp : Peripheral P u)
    (ht : IsParabolicPSL ((u : PSL2)⁻¹ * (a.deck : PSL2))) : ForwardEnd P u := by
  refine (forward_or_negative hP hp).resolve_right fun h => ?_
  have he : IsConj (proj (unipotent (-1))) (u : PSL2) := by
    obtain ⟨b, hb⟩ := isConj_iff.mp h
    refine isConj_iff.mpr ⟨b, ?_⟩
    have h₁ : unipotent (-1) = (unipotent 1)⁻¹ := by
      apply Subtype.ext
      change (unipotent (-1)).val = Matrix.adjugate (unipotent 1).val
      simp [Matrix.adjugate_fin_two, unipotent]
    rw [h₁, map_inv]
    change b * proj (unipotent 1) * b⁻¹ = (u : PSL2)⁻¹ at hb
    simpa [mul_assoc] using congrArg Inv.inv hb
  refine cuff_side_exclusion S S.leftFrontier ?_ hu ht he
  intro z hz
  obtain ⟨w, hw, rfl⟩ := S.leftSide hz
  rw [inv_smul_smul, neg_one_mul, neg_nonneg]
  exact (show w.re < 0 from hw).le

theorem positive_on_right (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    {u : Word} (hu : u ∈ componentStabilizer a S.right) (hp : Peripheral P u)
    (ht : IsParabolicPSL (((u⁻¹ : Word) : PSL2)⁻¹ * (a.deck : PSL2))) : ForwardEnd P u := by
  refine (forward_or_negative hP hp).resolve_right fun h => ?_
  refine cuff_side_exclusion S (s := 1) S.rightFrontier ?_
    ((componentStabilizer a S.right).inv_mem hu) ht h
  intro z hz
  obtain ⟨w, hw, rfl⟩ := S.rightSide hz
  rw [inv_smul_smul, one_mul]
  exact (show 0 < w.re from hw).le

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
