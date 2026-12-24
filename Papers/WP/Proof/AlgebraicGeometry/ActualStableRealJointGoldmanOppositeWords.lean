import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanUpperSquare

/-! Compute the displacement under a physical twist from two words on opposite sides. -/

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



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


local notation "up" => ((0,1,0,1) : Slot)
variable {Q R : Pair P L}


def Opposite (D : ReferencePants G P g) (j : I₀) (Q R : Pair P L) : Prop :=
  R.a = Q.a ∧ Q.a = (D.axis j).deck ∧
    Q.b ∈ componentStabilizer (D.axis j) (D.sides j).left ∧
    R.b ∈ componentStabilizer (D.axis j) (D.sides j).right

theorem one_translation (t : ℝ) : physicalAxisTranslation 1 t = proj (axialDiagonal t) := by
  change proj (1 * axialDiagonal t * (1 : SL₂)⁻¹) = _
  rw [one_mul,inv_one,mul_one]

theorem fixed_normalization {u v : Raw} (hu : ActualMarkedFrickePairNormalized Q.a Q.b u)
    (ha : v.val.hom Q.a = u.val.hom Q.a) (hb : v.val.hom Q.b = u.val.hom Q.b) :
    ActualMarkedFrickePairNormalized Q.a Q.b v := by
  obtain ⟨l,B,hl,hB,h₁,h₂⟩ := hu
  exact ⟨l,B,hl,hB,ha.trans h₁,hb.trans h₂⟩

theorem same_turn (q : X₀) {j : I₀} (h : Opposite D j Q R) (t : ℝ) :
    axialDistance Q R (toMarkedClass (Holonomy.turn F (Q.normalizedRep q) j t)) =
      axialDistance Q R q + t := by
  let u := Q.normalizedRep q
  have hn : ActualMarkedFrickePairNormalized Q.a Q.b u := (Q.normalized q).choose_spec.2
  have hu : NormalizesImageAxis u.val (D.axis j).deck 1 := by
    obtain ⟨l,B,hl,_,ha,_⟩ := hn
    unfold NormalizesImageAxis
    rw [← h.2.1,ha,one_translation]
    have he : physicalLength (axialDiagonal l : PSL2) = l := by
      exact (translationLength_diagonal _).trans (abs_of_pos hl)
    rw [he]
    exact ⟨hl,rfl⟩
  obtain ⟨_,hL,hR⟩ := turn_sides F u j t 1 hu
  have hd : Q.a ∈ componentStabilizer (D.axis j) (D.sides j).left := by
    rw [h.2.1]
    apply (D.sides j).edgeLeft
    rw [(D.sides j).edgeCyclic]
    exact Subgroup.mem_zpowers _
  have hv : ActualMarkedFrickePairNormalized Q.a Q.b (Holonomy.turn F u j t) :=
    fixed_normalization (Q := Q) hn (hL ⟨_,hd⟩) (hL ⟨_,h.2.2.1⟩)
  have he := hR ⟨R.b,h.2.2.2⟩
  rw [one_translation] at he
  have he' : upperSquare Q R (toMarkedClass (Holonomy.turn F u j t)) =
      Real.exp (2 * t) * upperSquare Q R q := by
    rw [distance_read hv]
    exact (congrArg (Holonomy.test up) he).trans (diagonal_upper _ _)
  rw [axialDistance,he',Real.log_mul (Real.exp_ne_zero _) (upper_square_pos h.1 q).ne',
    Real.log_exp,axialDistance]
  ring

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
