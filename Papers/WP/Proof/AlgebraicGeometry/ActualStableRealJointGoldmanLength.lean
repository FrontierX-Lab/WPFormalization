import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanGenerator

/-! The trace pairing with the physical twist generator differentiates hyperbolic length. -/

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



theorem generator_unique (A B : SL₂) (l : ℝ) (hl : 0 < l)
    (h : physicalAxisTranslation A l = physicalAxisTranslation B l) :
    generator A = generator B := by
  apply Jet.unique (axis_jet A)
  exact (axis_jet B).congr (Eventually.of_forall fun t =>
    actual_twist_translation_eq_of_normalizations B A _ hl h.symm t)

theorem length_trace_aux (X Y : Mat) (a : PSL2) (A : SL₂) (d : ℝ)
    (h : act a (generator A) = generator A)
    (he : X = Y + d • generator A - act a Y) :
    trace X (generator A) = d := by
  rw [he,trace_comm,trace_sub,trace_add,trace_smul,generator_norm]
  have hf : trace (generator A) (act a Y) = trace (generator A) Y := by
    exact (congrArg (fun T => trace T (act a Y)) h.symm).trans (trace_act _ _ _)
  rw [hf,mul_one,add_sub_cancel_left]

theorem jet_length {u : ℝ → PSL2} {X : Mat} (hu : Liftable u 0)
    (hX : Jet u X) (A : SL₂) (hl : 0 < physicalLength (u 0))
    (he : u 0 = physicalAxisTranslation A (physicalLength (u 0))) :
    HasDerivAt (fun t => physicalLength (u t)) (trace X (generator A)) 0 := by
  let l := fun t => physicalLength (u t)
  have hx := axial_of_frame _ A hl he
  obtain ⟨C,hC,hf⟩ := hu.frame hx
  have hc : Liftable (fun t => proj (C t)) 0 :=
    ⟨C,hC,Eventually.of_forall fun _ => rfl⟩
  have hD := ((hu.length hx).differentiableAt one_ne_zero).hasDerivAt
  let d := deriv l 0
  obtain ⟨Y,hy⟩ := direction hc 1
  obtain ⟨Z,hz⟩ := direction hc.inv 1
  have hY : Jet (fun t => proj (C t)) Y := hy id rfl (hasDerivAt_id _)
  have hZ : Jet (fun t => (proj (C t))⁻¹) Z := hz id rfl (hasDerivAt_id _)
  have hv : u 0 = proj (C 0) * proj (axialDiagonal (l 0)) * (proj (C 0))⁻¹ := by
    rw [← map_inv,← map_mul,← map_mul]
    exact hf.self_of_nhds.2
  have hg : generator (C 0) = generator A :=
    generator_unique _ _ _ hl (hf.self_of_nhds.2.symm.trans he)
  have hM := hY.conjugation hZ (diag_jet hD)
  have h' : X = Y + d • generator A - act (u 0) Y := by
    rw [hv,← hg,generator,← map_smul]
    apply hX.unique
    apply hM.congr
    filter_upwards [hf] with t ht
    change proj (C t) * proj (axialDiagonal (l t)) * (proj (C t))⁻¹ = _
    rw [← map_inv,← map_mul,← map_mul]
    exact ht.2.symm
  have hfix : act (u 0) (generator A) = generator A :=
    by rw [he,generator_fix]
  rw [length_trace_aux _ _ _ _ _ hfix h']
  exact hD

end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
