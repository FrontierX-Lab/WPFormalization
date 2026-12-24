import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanOppositeWords

/-! Detect disjoint twists by conjugating three words into one vertex group. -/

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


def OnOneSide (D : ReferencePants G P g) (j : I₀) (Q R : Pair P L) : Prop :=
  ∃ γ : Deck G.val,
    (∀ w ∈ ({Q.a,Q.b,R.b} : Set (Deck G.val)),
      γ * w * γ⁻¹ ∈ componentStabilizer (D.axis j) (D.sides j).left) ∨
    (∀ w ∈ ({Q.a,Q.b,R.b} : Set (Deck G.val)),
      γ * w * γ⁻¹ ∈ componentStabilizer (D.axis j) (D.sides j).right)

theorem common_action (u : Raw) {j : I₀} (h : OnOneSide D j Q R) (t : ℝ) :
    ∃ k : PSL2, ∀ w ∈ ({Q.a,Q.b,R.b} : Set (Deck G.val)),
      (Holonomy.turn F u j t).val.hom w = k * u.val.hom w * k⁻¹ := by
  let v := Holonomy.turn F u j t
  have hu : Regular (fun _ : ℝ => u) 0 := fun _ => Liftable.const _
  obtain ⟨B,_,hB⟩ := hu.axis F j
  obtain ⟨_,hL,hR⟩ := turn_sides F u j t (B 0) hB.self_of_nhds
  obtain ⟨γ,hγ⟩ := h
  have hc : ∃ k : PSL2, ∀ w ∈ ({Q.a,Q.b,R.b} : Set (Deck G.val)),
      v.val.hom (γ * w * γ⁻¹) = k * u.val.hom (γ * w * γ⁻¹) * k⁻¹ := by
    rcases hγ with hl|hr
    · refine ⟨1,fun w hw => ?_⟩
      rw [one_mul,inv_one,mul_one]
      exact hL ⟨_,hl w hw⟩
    exact ⟨_,fun w hw => hR ⟨_,hr w hw⟩⟩
  obtain ⟨k,hk⟩ := hc
  refine ⟨(v.val.hom γ)⁻¹ * k * u.val.hom γ,?_⟩
  intro w hw
  have he := hk w hw
  simp only [map_mul,map_inv] at he
  calc
    v.val.hom w = (v.val.hom γ)⁻¹ *
        (v.val.hom γ * v.val.hom w * (v.val.hom γ)⁻¹) * v.val.hom γ := by group
    _ = _ := by rw [he]; group


theorem other_turn (q : X₀) {j : I₀} (h : OnOneSide D j Q R) (t : ℝ) :
    axialDistance Q R (toMarkedClass (Holonomy.turn F (Q.normalizedRep q) j t)) =
      axialDistance Q R q := by
  let u := Q.normalizedRep q
  let v := Holonomy.turn F u j t
  obtain ⟨k,hk⟩ := common_action F u h t
  let a := markedFrickeConjugate k⁻¹ v
  have he (w) (hw : w ∈ ({Q.a,Q.b,R.b} : Set (Deck G.val))) :
      a.val.hom w = u.val.hom w := by
    change (markedFrickeConjugate k⁻¹ (Holonomy.turn F u j t)).val.hom w = _
    rw [markedFrickeConjugate_hom,hk w hw]
    group
  have hn : ActualMarkedFrickePairNormalized Q.a Q.b u := (Q.normalized q).choose_spec.2
  have hv := fixed_normalization (Q := Q) hn (he Q.a (by simp)) (he Q.b (by simp))
  have hc : toMarkedClass a = toMarkedClass (Holonomy.turn F (Q.normalizedRep q) j t) :=
    toMarkedClass_markedFrickeConjugate _ _
  rw [axialDistance,← hc,distance_read hv,he R.b (by simp)]
  rfl

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
