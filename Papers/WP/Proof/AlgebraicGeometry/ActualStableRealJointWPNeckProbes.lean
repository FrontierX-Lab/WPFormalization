import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredRebase

/-! Every other cuff and angle is fixed by the two component actions of a full turn. -/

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

include hl hr' in
theorem stationary_words {Q R : Pair P L} (h : OnOneSide D j Q R) :
    ∃ r : PSL2, ∀ w ∈ ({Q.a,Q.b,R.b} : Set (Deck G.val)),
      v.val.hom w = r * u.val.hom w * r⁻¹ := by
  obtain ⟨γ,hγ⟩ := h
  have hc : ∃ r : PSL2, ∀ w ∈ ({Q.a,Q.b,R.b} : Set (Deck G.val)),
      v.val.hom (γ * w * γ⁻¹) = r * u.val.hom (γ * w * γ⁻¹) * r⁻¹ := by
    rcases hγ with h₁|h₂
    · exact ⟨k,fun w hw => hl _ (h₁ w hw)⟩
    refine ⟨k * (u.val.hom (D.axis j).deck)⁻¹,fun w hw => ?_⟩
    rw [hr' _ (h₂ w hw)]
    simp only [map_inv,map_mul]
    group
  obtain ⟨r,hr⟩ := hc
  refine ⟨(v.val.hom γ)⁻¹ * r * u.val.hom γ,?_⟩
  intro w hw
  have he := hr w hw
  simp only [map_mul,map_inv] at he
  calc
    v.val.hom w = (v.val.hom γ)⁻¹ *
        (v.val.hom γ * v.val.hom w * (v.val.hom γ)⁻¹) * v.val.hom γ := by group
    _ = _ := by rw [he]; group

include hl hr' in
theorem other_cuff (i : Fin d₀) (hi : i ≠ j) :
    let x := toMarkedClass u
    let y := toMarkedClass v
    cuff D i y = cuff D i x ∧ raw (intrinsicFN F) y i = raw (intrinsicFN F) x i := by
  let Q := leftProbe F i
  let R := rightProbe F i
  have hh := probes_around F i
  obtain ⟨r,hr⟩ := stationary_words j u v k hl hr' (hh.2 j hi.symm)
  let x := Q.normalizedRep (toMarkedClass u)
  have hx : toMarkedClass x = toMarkedClass u := (Q.normalized _).choose_spec.1
  obtain ⟨b,hb⟩ := conjugate_of_marked_class_eq u x hx.symm
  let y := markedFrickeConjugate (b⁻¹ * r⁻¹) v
  have hy : toMarkedClass y = toMarkedClass v := toMarkedClass_markedFrickeConjugate _ _
  have he (w) (hw : w ∈ ({Q.a,Q.b,R.b} : Set (Deck G.val))) :
      y.val.hom w = x.val.hom w := by
    rw [hb, show y = markedFrickeConjugate _ _ from rfl,markedFrickeConjugate_hom,hr w hw]
    group
  have hn : ActualMarkedFrickePairNormalized Q.a Q.b x := (Q.normalized _).choose_spec.2
  have hv := fixed_normalization (Q := Q) hn (he Q.a (by simp)) (he Q.b (by simp))
  constructor
  · have ha := he Q.a (by simp)
    rw [show Q.a = (D.axis i).deck from hh.1.2.1] at ha
    rw [← hy,← hx,← chart_length F,← chart_length F,F.actualLength,F.actualLength,ha]
  change axialDistance Q R (toMarkedClass v) = axialDistance Q R (toMarkedClass u)
  rw [axialDistance,← hy,distance_read hv,he R.b (by simp)]
  rfl

end Filling.Developing
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
