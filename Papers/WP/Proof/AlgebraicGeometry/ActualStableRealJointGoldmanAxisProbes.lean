import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNonseparatingWords

/-! Build the two axial probes unconditionally and a full angle system for one cuff. -/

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


open WP.V5.Local.CoreCover WP.V5.RootedHolonomy.PositiveFrame
open scoped UpperHalfPlane Pointwise


def straddles (D : ReferencePants G P g) (j : I₀) (v w : Deck G.val) : Prop :=
  v ∈ componentStabilizer (D.axis j) (D.sides j).left ∧
    w ∈ componentStabilizer (D.axis j) (D.sides j).right ∧
    ¬ Commute (D.axis j).deck v ∧ ¬ Commute (D.axis j).deck w

include F in
theorem crossing_words (j : I₀) : ∃ v w, straddles D j v w := by
  have he :
      (∃ v ∈ componentStabilizer (D.axis j) (D.sides j).left, ¬ Commute (D.axis j).deck v) ∧
      (∃ w ∈ componentStabilizer (D.axis j) (D.sides j).right, ¬ Commute (D.axis j).deck w) := by
    rcases D.presentation j with h|⟨S,h⟩
    · exact separating_words F h
    exact ⟨nonsep_left F h,nonsep_right F h⟩
  obtain ⟨⟨v,hv,hv'⟩,⟨w,hw,hw'⟩⟩ := he
  exact ⟨v,w,hv,hw,hv',hw'⟩

theorem opposite_pair {j : I₀} {v w : Deck G.val} (h : straddles D j v w) :
    Opposite D j (auxiliaryPair F j v h.2.2.1) (auxiliaryPair F j w h.2.2.2) := by
  have ha : (D.axis j).deck ∈ wallStabilizer (D.axis j) := by
    rw [(D.sides j).edgeCyclic]
    exact Subgroup.mem_zpowers _
  let L := componentStabilizer (D.axis j) (D.sides j).left
  let R := componentStabilizer (D.axis j) (D.sides j).right
  exact ⟨rfl,rfl,L.mul_mem (L.mul_mem h.1 ((D.sides j).edgeLeft ha)) (L.inv_mem h.1),
    R.mul_mem (R.mul_mem h.2.1 ((D.sides j).edgeRight ha)) (R.inv_mem h.2.1)⟩


include F in
theorem opposite_every (j : I₀) : ∃ Q R : Pair P L, Opposite D j Q R := by
  obtain ⟨v,w,h⟩ := crossing_words F j
  exact ⟨_,_,opposite_pair F h⟩

theorem coordinate_on_axis (j : I₀) :
    ∃ Q R : Pair P L, (∀ q, axisSquare Q q = Real.exp (cuff D j q)) ∧
      (∀ q, 0 < upperSquare Q R q) ∧
      ∀ (q : X₀) (t : ℝ),
        axialDistance Q R (shift F q (Function.update 0 j t)) = axialDistance Q R q + t := by
  obtain ⟨Q,R,h⟩ := opposite_every F j
  refine ⟨Q,R,axis_exp F h.2.1,upper_square_pos h.1,fun q t => ?_⟩
  have hv : toMarkedClass (Q.normalizedRep q) = shift F q 0 :=
    (Q.normalized q).choose_spec.1.trans (shift_zero F q).symm
  have he := turn_step F j t hv
  simp only [Pi.zero_apply,zero_add] at he
  rw [← he]
  exact same_turn F q h t

include F in
theorem around_dimension_one (h : d₀ = 1) : ∃ a b : I₀ → Pair P L,
    ∀ j, Around D j (a j) (b j) := by
  choose a b hab using opposite_every F
  refine ⟨a,b,fun j => ⟨hab j,?_⟩⟩
  intro k hkj
  apply (hkj (Fin.ext ?_)).elim
  have hj := j.isLt
  have hk := k.isLt
  omega

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
