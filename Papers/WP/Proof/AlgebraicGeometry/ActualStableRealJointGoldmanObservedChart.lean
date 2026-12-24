import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanProbeHomeomorphism

/-! Descend continuity of normalized word coordinates directly through both quotients. -/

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


theorem test_continuous (r : Slot) : Continuous (Holonomy.test r) := by
  have hq : Topology.IsQuotientMap proj := QuotientGroup.isQuotientMap_mk _
  rw [hq.continuous_iff]
  have he : Holonomy.test r ∘ proj = Holonomy.quad r := funext (test_proj r)
  rw [he]
  have hc (i j : Fin 2) : Continuous (fun A : SL₂ => A.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact (hc _ _).mul (hc _ _)

theorem normalized_continuous (Q : Pair P L) : Continuous Q.normalizedRep := by
  have hq : Topology.IsQuotientMap (BorderedWP.toMarkedClass (P := P) (L := L)) :=
    isQuotientMap_quot_mk
  rw [hq.continuous_iff,continuous_iff_continuousAt]
  intro v
  obtain ⟨f,hf,he⟩ := actual_marked_fricke_pair_normalization_locally v Q.a Q.b
    (Q.second v) (Q.normalized (toMarkedClass v))
  apply hf.congr
  filter_upwards [he] with u hu
  exact actual_marked_fricke_pair_normalized_unique Q.a Q.b _ _ hu.2
    (Q.normalized _).choose_spec.2 (hu.1.trans (Q.normalized _).choose_spec.1.symm)

theorem read_continuous (Q : Pair P L) (r : Deck G.val × Slot) : Continuous (Q.read r) :=
  (test_continuous r.2).comp ((continuous_representation_evaluation G r.1).comp
    (continuous_subtype_val.comp (normalized_continuous Q)))

theorem chart_angles (h : ∀ j, Around D j (a j) (b j)) : Continuous (axialList a b) := by
  apply continuous_pi
  intro j
  have hc : Continuous (upperSquare (a j) (b j)) := read_continuous _ _
  exact (hc.log (fun q => (upper_square_pos (h j).1.1 q).ne')).div_const _

def observedFN (h : ∀ j, Around D j (a j) (b j)) : ClassicalFNCoordinates D L :=
  axialFN F h (chart_angles h)

theorem observed_measure (h : ∀ j, Around D j (a j) (b j)) :
    BorderedWP.markedFNMeasure (observedFN F h) = BorderedWP.markedFNMeasure F :=
  actual_bordered_markedFNMeasure_independent_twist_origin _ _

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
