import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentralExtension

/-! Prove conjugation invariance of the corrected peripheral residue. -/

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


open scoped ComplexConjugate
variable {a b : Fin (WP.dimension g n) → Pair P L}


variable {j : Fin (WP.dimension g n)}


variable {ρ : BorderedWP.MarkedRepresentation P L} {U W : Deck G.val → Mat}
    {a b t : Deck G.val} {X Y : Mat} {z : Deck G.val → ℝ}

theorem cap_transport (hw : Cocycle ρ W) (hc : b * t = t * a) (hy : W a = cob ρ Y a) :
    W b = cob ρ (W t + act (ρ.val.hom t) Y) b := by
  have he := hw b t
  rw [hc,hw t a,hy,cob,map_sub] at he
  have ht : act (ρ.val.hom t) (act (ρ.val.hom a) Y) =
      act (ρ.val.hom b) (act (ρ.val.hom t) Y) := by
    rw [← act_mul,← map_mul,← hc,map_mul,act_mul]
  rw [ht] at he
  rw [cob,map_add,eq_sub_of_add_eq he.symm]
  abel

theorem primitive_transport (hu : Cocycle ρ U) (hc : b * t = t * a)
    (hy : W a = cob ρ Y a) :
    primitive ρ U (W t + act (ρ.val.hom t) Y) b =
      primitive ρ U Y a + cup ρ U W b t - cup ρ U W t a := by
  have he := hu b t
  rw [hc,hu t a] at he
  have h₁ := congrArg (fun X => trace X (act (ρ.val.hom b) (act (ρ.val.hom t) Y))) he.symm
  rw [trace_add_left,trace_act,← act_mul,← map_mul,hc,map_mul,act_mul,trace_add_left,
      trace_act] at h₁
  rw [primitive_add,primitive,primitive,primitive,cup,cup,hy,cob,map_sub,trace_sub,
      ← act_mul,← map_mul,hc,map_mul,act_mul]
  linarith only [h₁]

theorem residue_transport (hu : Cocycle ρ U) (hw : Cocycle ρ W) (hz : cup ρ U W = diff z)
    (hc : IsConj a b) (hx : U b = cob ρ X b)
    (hy : W a = cob ρ Y a) {Y' : Mat} (hy' : W b = cob ρ Y' b) :
    z a - primitive ρ U Y a = z b - primitive ρ U Y' b := by
  obtain ⟨t,ht⟩ := isConj_iff.mp hc
  have he : b * t = t * a := by rw [← ht,inv_mul_cancel_right]
  rw [primitive_independent ρ U W b X Y' _ hx hy' (cap_transport hw he hy),
    primitive_transport hu he hy,hz,diff,diff,he]
  ring
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
