import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckProbes

/-! The reflected marking gains exactly one positive normalized twist and nothing else. -/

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

open scoped MatrixGroups UpperHalfPlane ComplexConjugate Real
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open Function.Periodic
local notation "I₀" => Complex.I
local notation "SL₂" => SL(2, ℝ)

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {v : E → BorderedWP.MarkedRepresentation P L}

open WP.V5.Spectral.PantsConjugacyProof Observation
open WP.Geometry.HyperbolicModel.Axial.Classification
namespace Filling.Developing
local notation "up" => ((0, 1, 0, 1) : Slot)
local notation "T₀" => WP.Geometry.HyperbolicModel.Axial.diagonal

variable (j : Fin (WP.dimension g n)) (u v : BorderedWP.MarkedRepresentation P L) (k : PSL2)
    (hl : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).left,
      v.val.hom w = k * u.val.hom w * k⁻¹)
    (hr' : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).right,
      v.val.hom w = k * u.val.hom (((D.axis j).deck)⁻¹ * w * (D.axis j).deck) * k⁻¹)

open Reflection WP.V5.Local.ConformalWitness.ScreenedFiniteCap
include hl hr' in
theorem signed_meridian
    (e : MulAut (Deck G.val)) (κ : Raw → Raw)
    (hκ : ∀ (r : Raw) b, (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))
    (h : CuffReversal D e) :
    let x := classReflection e κ hκ (toMarkedClass u)
    let y := classReflection e κ hκ (toMarkedClass v)
    waist D y = waist D x ∧
      ∀ i, raw F y i / cuff D i y = raw F x i / cuff D i x + if i = j then 1 else 0 := by
  let x := toMarkedClass u
  let y := toMarkedClass v
  let μ := classReflection e κ hκ
  have ht := full_turn F j u v k hl hr'
  have hw : waist D y = waist D x := by
    funext i
    by_cases hi : i = j
    · subst i
      exact ht.1
    exact (other_cuff F j u v k hl hr' i hi).1
  have hw' : waist D (μ y) = waist D (μ x) := by
    funext i
    rw [waist,waist,reflection_cuff F e κ hκ h,reflection_cuff F e κ hκ h]
    exact congrFun hw i
  refine ⟨hw',fun i => ?_⟩
  have hm := congrFun (raw_mirror_sum F e κ hκ h (equal_logs hw)) i
  rw [Pi.add_apply,Pi.add_apply] at hm
  have hi := distance_gap F y x (probes_around F i) hw
  change raw (intrinsicFN F) x i - raw (intrinsicFN F) y i = _ at hi
  have he : cuff D i (μ y) = cuff D i (μ x) := congrFun hw' i
  change raw F (μ y) i / cuff D i (μ y) = raw F (μ x) i / cuff D i (μ x) + _
  rw [he]
  by_cases h₀ : i = j
  · subst i
    rw [ite_eq_left rfl,reflection_cuff F e κ hκ h]
    have hp : 0 < cuff D j x := ((F.chart x).property j).trans_eq (chart_length F x j)
    have hj : raw (intrinsicFN F) y j = raw (intrinsicFN F) x j - cuff D j x := ht.2.1
    have he' : raw F (μ y) j = raw F (μ x) j + cuff D j x := by
      change raw F (μ y) j + raw F y j = raw F (μ x) j + raw F x j at hm
      linarith only [hi,hj,hm]
    rw [he', add_div, div_self hp.ne']
  have hj : raw (intrinsicFN F) y i = raw (intrinsicFN F) x i :=
    (other_cuff F j u v k hl hr' i h₀).2
  have he' : raw F (μ y) i = raw F (μ x) i := by
    change raw F (μ y) i + raw F y i = raw F (μ x) i + raw F x i at hm
    linarith only [hi,hj,hm]
  rw [he',ite_eq_right h₀,add_zero]

end Filling.Developing
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
