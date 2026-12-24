import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSeparatingWords

/-! Find noncommuting words on each bank of a nonseparating axis. -/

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


theorem transported_word {j : I₀} (S : NonseparatingSides (D.sides j))
    {w : Deck G.val} (hw : w ∈ componentStabilizer (D.axis j) (D.sides j).left) :
    S.stableLetter * w * S.stableLetter⁻¹ ∈
      componentStabilizer (D.axis j) (D.sides j).right := by
  have he : S.stableLetter • componentRegion (D.axis j) (D.sides j).left =
      componentRegion (D.axis j) (D.sides j).right := S.sideImage
  rw [componentStabilizer,← he,MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact ⟨w,hw,rfl⟩

include F in
theorem nonsep_left {j : I₀} {S : NonseparatingSides (D.sides j)}
    (h : NonseparatingPresentation.{0} S) :
    ∃ v ∈ componentStabilizer (D.axis j) (D.sides j).left,
      ¬ Commute (D.axis j).deck v := by
  by_contra! hc
  let a := (D.axis j).deck
  have ha : a ∈ wallStabilizer (D.axis j) := by
    rw [(D.sides j).edgeCyclic]
    exact Subgroup.mem_zpowers _
  have ht : Commute a S.stableLetter := by
    apply Commute.inv_right_iff.mp
    apply axis_conjugate F
    rw [inv_inv]
    exact hc _ (S.conjugateEdgeLeft ⟨a,ha⟩)
  let K := Subgroup.centralizer ({a} : Set (Deck G.val))
  have hl : componentStabilizer (D.axis j) (D.sides j).left ≤ K :=
    fun w hw => Subgroup.mem_centralizer_singleton_iff.mpr (hc w hw).symm.eq
  obtain ⟨t,hn⟩ := noncentral_axis F j
  have hk := hnn_generate h K hl (Subgroup.mem_centralizer_singleton_iff.mpr ht.symm.eq) t
  exact hn (Subgroup.mem_centralizer_singleton_iff.mp hk).symm


include F in
theorem nonsep_right {j : I₀} {S : NonseparatingSides (D.sides j)}
    (h : NonseparatingPresentation.{0} S) :
    ∃ w ∈ componentStabilizer (D.axis j) (D.sides j).right,
      ¬ Commute (D.axis j).deck w := by
  by_contra! hc
  let a := (D.axis j).deck
  have ha : a ∈ componentStabilizer (D.axis j) (D.sides j).left := by
    apply (D.sides j).edgeLeft
    rw [(D.sides j).edgeCyclic]
    exact Subgroup.mem_zpowers _
  have ht : Commute a S.stableLetter :=
    axis_conjugate F _ _ (hc _ (transported_word S ha))
  obtain ⟨v,hv,hn⟩ := nonsep_left F h
  have hh := (hc _ (transported_word S hv)).map (MulAut.conj S.stableLetter⁻¹)
  have he : (MulAut.conj S.stableLetter⁻¹) a = a := by
    rw [MulAut.conj_apply,← ht.inv_right.eq,mul_assoc,mul_inv_cancel,mul_one]
  have hv' : (MulAut.conj S.stableLetter⁻¹) (S.stableLetter * v * S.stableLetter⁻¹) = v := by
    rw [MulAut.conj_apply]
    group
  rw [he,hv'] at hh
  exact hn hh
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
