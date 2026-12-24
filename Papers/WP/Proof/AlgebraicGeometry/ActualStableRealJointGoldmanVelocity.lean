import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLength

/-! Right logarithmic velocities on every deck word are genuine group cocycles. -/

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
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)


def Along (u : ℝ → Raw) (U : Co) : Prop :=
  ∀ b, Jet (fun t => (u t).val.hom b) (U b)

def Cocycle (ρ : Raw) (U : Co) : Prop :=
  ∀ a b, U (a*b) = U a + act (ρ.val.hom a) (U b)

theorem Along.cocycle {u : ℝ → Raw} {U : Co} (h : Along u U) : Cocycle (u 0) U := by
  intro a b
  apply (h (a*b)).unique
  exact ((h a).mul (h b)).congr (Eventually.of_forall fun t =>
    ((u t).val.hom.map_mul _ _).symm)

def velocity {u : E → Raw} {x : E} (h : Regular u x) (v : E) : Co :=
  fun b => (direction (h b) v).choose

theorem velocity_along {u : E → Raw} {x v : E} (h : Regular u x) (γ : ℝ → E)
    (hγ : γ 0 = x) (hd : HasDerivAt γ v 0) : Along (u ∘ γ) (velocity h v) :=
  fun b => (direction (h b) v).choose_spec γ hγ hd

theorem velocity_cocycle {u : E → Raw} {x : E} (h : Regular u x) (v : E) :
    Cocycle (u x) (velocity h v) := by
  let γ := fun t : ℝ => x + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hγ : γ 0 = x := by simp [γ]
  have ht := (velocity_along h γ hγ hd).cocycle
  rwa [Function.comp_apply,hγ] at ht

theorem velocity_length {u : E → Raw} {x : E} (h : Regular u x) (v : E)
    (b : Word) (A : SL₂) (ha : NormalizesImageAxis (u x).val b A) :
    trace (velocity h v b) (generator A) =
      fderiv ℝ (fun z => physicalLength ((u z).val.hom b)) x v := by
  let γ := fun t : ℝ => x + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hγ : γ 0 = x := by simp [γ]
  have hs : ContDiffAt ℝ 1 γ 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have he := h.comp hs hγ
  have hl : NormalizesImageAxis ((u ∘ γ) 0).val b A := by
    rw [Function.comp_apply,hγ]
    exact ha
  have hJ := jet_length (he b) (velocity_along h γ hγ hd b) A hl.1 hl.2
  have ht := ((h b).length (axial_of_frame _ A ha.1 ha.2)).differentiableAt one_ne_zero
  have ht' := (show DifferentiableAt ℝ (fun z => physicalLength ((u z).val.hom b))
    (γ 0) by rw [hγ]; exact ht).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  rw [hγ] at ht'
  exact hJ.unique ht'

include F in
theorem velocity_cuff {u : E → Raw} {x : E} (h : Regular u x) (v : E)
    (i : Fin d₀) (A : SL₂) (ha : NormalizesImageAxis (u x).val (D.axis i).deck A) :
    trace (velocity h v (D.axis i).deck) (generator A) =
      fderiv ℝ (cuff D i ∘ BorderedWP.toMarkedClass ∘ u) x v := by
  have he : cuff D i ∘ BorderedWP.toMarkedClass ∘ u =
      fun z => physicalLength ((u z).val.hom (D.axis i).deck) := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,← Origin.chart_length F,F.actualLength]
  rw [he,velocity_length h v _ A ha]

end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
