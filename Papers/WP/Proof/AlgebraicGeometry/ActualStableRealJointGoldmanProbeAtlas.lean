import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanProbeContinuity

/-! Period charts give continuity of every probe on the marked quotient. -/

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


theorem represented_angles {a' b' : I₀ → Pair P L}
    (h : ∀ j, Around D j (a' j) (b' j)) (hm : Represented m x) :
    ContDiffAt ℝ 1 (axialList a' b' ∘ m) x :=
  contDiffAt_pi.mpr fun j => distance_regular (h j).1.1 hm

include F in
theorem every_angle {a' b' : I₀ → Pair P L}
    (h : ∀ j, Around D j (a j) (b j)) (h' : ∀ j, Around D j (a' j) (b' j))
    (hm : Represented m x) (hp : ProbePeriods D a b m x) :
    ContinuousAt (axialList a' b') (m x) := by
  have he := probe_open F h hm hp
  have hc := (represented_angles h' hm).continuousAt.tendsto
  rw [Tendsto,← Filter.map_map,he] at hc
  exact hc

include F in
theorem atlas_angles {w : Idx → V → ℝ} (ha : WordAtlas hr D J w)
    (h : ∀ j, Around D j (a j) (b j)) : Continuous (axialList a b) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨i,y,hy,hq⟩ := chart_rep (hr := hr) J (forgetMarking P L q)
  obtain ⟨v,hv,ht⟩ := ha i y hy
  obtain ⟨hv',p,he⟩ := hv.self_of_nhds
  obtain ⟨k,hk⟩ := (C.orbit_fibres (toMarkedClass (v y)) q).mp (he.symm.trans hq)
  obtain ⟨a',b',s,t,c,h',_,_,_,hp⟩ := (ht k).self_of_nhds
  have hh := every_angle F h' h ((represented_raw hv').move C k) hp.self_of_nhds.1
  rw [← hk]
  exact hh

theorem shift_cont (F : ClassicalFNCoordinates D L) :
    Continuous (fun p : X₀ × L₀ => shift F p.1 p.2) := by
  have hc := (continuous_subtype_val.comp F.chart.continuous).comp
    (continuous_fst (X := X₀) (Y := L₀))
  exact F.chart.symm.continuous.comp
    ((hc.fst.prodMk (hc.snd.add continuous_snd)).subtype_mk _)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
