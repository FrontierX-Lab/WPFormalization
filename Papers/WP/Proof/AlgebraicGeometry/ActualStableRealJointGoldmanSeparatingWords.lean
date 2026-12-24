import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAuxiliaryAxis

/-! A twist by one cuff length detects noncentral words on both separating sides. -/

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


theorem twist_changed (u : Raw) (j : I₀) {t : ℝ} (ht : 0 < t) :
    toMarkedClass (Holonomy.turn F u j t) ≠ toMarkedClass u := by
  intro h
  have he := F.actualTwist _ _ _ _ (turn_eq F u j t)
  rw [h] at he
  have hv := congrFun (congrArg Prod.snd he) j
  apply ht.ne'
  simpa using hv

theorem same_raw {u v : Raw} {j : I₀} (h : SeparatingPresentation.{0} (D.sides j))
    (hl : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).left, u.val.hom w = v.val.hom w)
    (hr : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).right, u.val.hom w = v.val.hom w) :
    u = v := by
  apply Subtype.ext
  apply (show Function.Injective (fun v : FN.Representation G => v.hom) from by
    rintro ⟨a⟩ ⟨b⟩ h'
    exact congrArg FN.Representation.mk h')
  ext w
  exact sep_generate h (u.val.hom.eqLocus v.val.hom) (fun _ hy => hl _ hy)
    (fun _ hy => hr _ hy) w


include F in
theorem separating_words {j : I₀} (h : SeparatingPresentation.{0} (D.sides j)) :
    (∃ v ∈ componentStabilizer (D.axis j) (D.sides j).left, ¬ Commute (D.axis j).deck v) ∧
    (∃ w ∈ componentStabilizer (D.axis j) (D.sides j).right, ¬ Commute (D.axis j).deck w) := by
  let u := rep (F.chart.symm ⟨(fun _ => 1,0),fun _ => zero_lt_one⟩)
  let a := (D.axis j).deck
  let t := physicalLength (u.val.hom a)
  have hu : Regular (fun _ : ℝ => u) 0 := fun _ => Liftable.const _
  obtain ⟨Q,_,hQ⟩ := hu.axis F j
  have hA : NormalizesImageAxis u.val a (Q 0) := hQ.self_of_nhds
  have hn := twist_changed F u j hA.1
  obtain ⟨_,hL,hR⟩ := turn_sides F u j t _ hA
  have hv (w) (hw : w ∈ componentStabilizer (D.axis j) (D.sides j).right) :
      (Holonomy.turn F u j t).val.hom w =
      u.val.hom a * u.val.hom w * (u.val.hom a)⁻¹ := by
    have he := hR ⟨w,hw⟩
    have hA' : u.val.hom a = physicalAxisTranslation (Q 0) t := hA.2
    rw [← hA'] at he
    exact he
  constructor
  · by_contra! hc
    have he : Holonomy.turn F u j t = markedFrickeConjugate (u.val.hom a) u := by
      apply same_raw (j := j) h
      · intro v hv'
        rw [markedFrickeConjugate_hom]
        have hm : Commute (u.val.hom a) (u.val.hom v) := (hc v hv').map _
        rw [hm.eq,mul_assoc,mul_inv_cancel,mul_one]
        exact hL ⟨v,hv'⟩
      intro w hw
      rw [markedFrickeConjugate_hom,hv w hw]
    exact hn ((congrArg BorderedWP.toMarkedClass he).trans
      (toMarkedClass_markedFrickeConjugate _ _))
  by_contra! hc
  have he : Holonomy.turn F u j t = u := by
    apply same_raw (j := j) h (fun v hv' => hL ⟨v,hv'⟩)
    intro w hw
    have hm : Commute (u.val.hom a) (u.val.hom w) := (hc w hw).map _
    rw [hv w hw,hm.eq,mul_assoc,mul_inv_cancel,mul_one]
  exact hn (congrArg BorderedWP.toMarkedClass he)
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
