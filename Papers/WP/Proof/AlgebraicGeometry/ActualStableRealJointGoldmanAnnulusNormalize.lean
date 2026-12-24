import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusSide
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRawRatio

/-! Normalize both end markings by the same left-hand pair. -/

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

theorem full_normalized (j : Fin d₀) (u v : Raw) (k : PSL2)
    (hl : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).left,
      v.val.hom w = k * u.val.hom w * k⁻¹)
    (hr : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).right,
      v.val.hom w = k * u.val.hom (((D.axis j).deck)⁻¹ * w * (D.axis j).deck) * k⁻¹) :
    let Q := leftProbe F j
    let R := rightProbe F j
    let x := Q.normalizedRep (toMarkedClass u)
    let y := Q.normalizedRep (toMarkedClass v)
    y.val.hom ((D.axis j).deck) = x.val.hom ((D.axis j).deck) ∧
      y.val.hom R.b = x.val.hom (((D.axis j).deck)⁻¹ * R.b * (D.axis j).deck) := by
  let Q := leftProbe F j
  let R := rightProbe F j
  let x := Q.normalizedRep (toMarkedClass u)
  have hq : toMarkedClass x = toMarkedClass u := (Q.normalized _).choose_spec.1
  obtain ⟨d, hd⟩ := conjugate_of_marked_class_eq u x hq.symm
  let y := markedFrickeConjugate (d⁻¹ * k⁻¹) v
  have hy : toMarkedClass y = toMarkedClass v := toMarkedClass_markedFrickeConjugate _ _
  have he (a b : Word) (hab : v.val.hom a = k * u.val.hom b * k⁻¹) :
      y.val.hom a = x.val.hom b := by
    rw [hd, show y = markedFrickeConjugate _ _ from rfl, markedFrickeConjugate_hom, hab]
    group
  have h₁ : y.val.hom ((D.axis j).deck) = x.val.hom ((D.axis j).deck) := by
    refine he _ _ (hl _ ?_)
    apply (D.sides j).edgeLeft
    rw [(D.sides j).edgeCyclic]
    exact Subgroup.mem_zpowers _
  have hop : Opposite D j Q R := (probes_around F j).1
  have hn : ActualMarkedFrickePairNormalized Q.a Q.b x := (Q.normalized _).choose_spec.2
  have hz : ActualMarkedFrickePairNormalized Q.a Q.b y :=
    fixed_normalization (Q := Q) hn (hop.2.1.symm ▸ h₁) (he _ _ (hl _ hop.2.2.1))
  have hy' : Q.normalizedRep (toMarkedClass v) = y :=
    actual_marked_fricke_pair_normalized_unique Q.a Q.b _ _
      (Q.normalized _).choose_spec.2 hz ((Q.normalized _).choose_spec.1.trans hy.symm)
  dsimp only
  rw [hy']
  exact ⟨h₁, he _ _ (hr _ hop.2.2.2)⟩

end Filling.Developing
end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
