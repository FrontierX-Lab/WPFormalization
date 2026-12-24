import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanComparison

/-! Quadratic observations detect every nonzero infinitesimal projective motion. -/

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


theorem Jet.test_zero {f : ℝ → PSL2} {X : Mat} (h : Jet f X)
    (hz : ∀ r, HasDerivAt (fun t => test r (f t)) 0 0) : X = 0 := by
  obtain ⟨A,hA,ha⟩ := h
  have hp (i j k l : Fin 2) :
      (X * (A 0).val) i j * A 0 k l + A 0 i j * (X * (A 0).val) k l = 0 := by
    have ht := (ha i j).mul (ha k l)
    apply ht.unique
    apply (hz (i,j,k,l)).congr_of_eventuallyEq
    filter_upwards [hA] with t h'
    rw [← h',test_proj]
    rfl
  have hn : ∃ i j, A 0 i j ≠ 0 := by
    by_contra! hi
    have he := (A 0).property
    rw [Matrix.det_fin_two] at he
    simp [hi] at he
  obtain ⟨i,j,hij⟩ := hn
  have hq : (X * (A 0).val) i j = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hij
    linarith only [hp i j i j]
  have hx : X * (A 0).val = 0 := by
    ext k l
    have ht := hp i j k l
    rw [hq,zero_mul,zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_left hij
  rw [← mul_one X,← mul_inv (A 0),← mul_assoc,hx,zero_mul]

theorem Along.test_zero {u : ℝ → Raw} {U : Co} (h : Along u U)
    (hz : ∀ b r, HasDerivAt (fun t => test r ((u t).val.hom b)) 0 0) : U = 0 :=
  funext fun b => (h b).test_zero (hz b)

open BorderedWP

variable (Q : Pair P L)

theorem normalized_regular {u : E → Raw} {x : E} (h : Regular u x) :
    Regular (Q.normalizedRep ∘ toMarkedClass ∘ u) x := by
  obtain ⟨a,ha,he⟩ := local_gauge Q h
  intro b
  exact ((ha.mul (h b)).mul ha.inv).congr (he.mono fun _ hz => (hz b).symm)

theorem normalized_zero {u : ℝ → Raw} {U : Co} (hu : Regular u 0) (hU : Along u U)
    (hz : ∀ j, HasDerivAt (fun t => Q.read j (toMarkedClass (u t))) 0 0) :
    ∃ X, U = cob (u 0) X := by
  let w := Q.normalizedRep ∘ toMarkedClass ∘ u
  have hw : Regular w 0 := normalized_regular Q hu
  have hw0 : velocity hw 1 = 0 :=
    (velocity_along hw id rfl (hasDerivAt_id _)).test_zero (fun b r => hz (b,r))
  have hw' : Along w 0 := hw0 ▸ velocity_along hw id rfl (hasDerivAt_id _)
  obtain ⟨f,hf,he⟩ := local_gauge Q hu
  obtain ⟨X,hx⟩ := direction hf.inv 1
  obtain ⟨Y,hy⟩ := direction hf 1
  have hx' : Jet (fun t => (f t)⁻¹) X := hx id rfl (hasDerivAt_id _)
  have hy' : Jet (fun t => ((f t)⁻¹)⁻¹) Y :=
    (hy id rfl (hasDerivAt_id _)).congr (Eventually.of_forall fun t => (inv_inv _).symm)
  refine ⟨X,?_⟩
  funext b
  have ht : ∀ᶠ t in 𝓝 0, (f t)⁻¹ * (w t).val.hom b * ((f t)⁻¹)⁻¹ = (u t).val.hom b := by
    filter_upwards [he] with t ht
    change _ * (Q.normalizedRep _).val.hom b * _ = _
    rw [Function.comp_apply,ht b]
    group
  have hh := (hx'.conjugation hy' (hw' b)).congr ht
  rw [Pi.zero_apply,map_zero,add_zero,ht.self_of_nhds] at hh
  exact (hU b).unique hh


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
