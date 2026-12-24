import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyNormalize

/-! Continuity, regular readings and changes of marking for smooth PSL representations. -/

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

theorem Liftable.continuous {u : E → PSL2} {x : E} (h : Liftable u x) :
    ContinuousAt u x := by
  obtain ⟨A,hA,hf⟩ := h
  have ha : ContinuousAt A x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hA i j).continuousAt)
  have hp : Continuous proj := continuous_quot_mk
  exact (hp.continuousAt.comp ha).congr hf

theorem Regular.continuous {u : E → Raw} {x : E} (h : Regular u x) :
    ContinuousAt u x := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have hi : Topology.IsInducing (fun v : FN.Representation G => fun b => v.hom b) := ⟨rfl⟩
  apply hi.continuousAt_iff.mpr
  exact continuousAt_pi.mpr fun b => (h b).continuous

theorem Represented.continuous {u : E → X₀} {x : E} (h : Represented u x) :
    ContinuousAt u x := by
  obtain ⟨a,ha,he⟩ := h
  have hp : Continuous (BorderedWP.toMarkedClass (P := P) (L := L)) := continuous_quot_mk
  exact (hp.continuousAt.comp ha.continuous).congr he

theorem Represented.move {u : E → X₀} {x : E} (h : Represented u x)
    (C : BorderedWP.InversePrecompositionAction P L M) (b : MappingClass P M) :
    Represented (BorderedWP.move P L C b ∘ u) x := by
  obtain ⟨a,ha,he⟩ := h
  let _ := M.inner_normal
  obtain ⟨q,hq⟩ := QuotientGroup.mk_surjective (b : M.geometricAut ⧸ M.inner)
  change mappingClassOf P M q = b at hq
  subst b
  let v (z : E) : Raw := ⟨BorderedWP.precompose P L q (a z), C.admissible q (a z)⟩
  refine ⟨v,fun w => ha (q.val.symm w),?_⟩
  filter_upwards [he] with z hz
  rw [Function.comp_apply,← hz]
  exact (C.on_representatives q _).symm

theorem Represented.observation {u : E → X₀} {x : E} (h : Represented u x)
    (Q : Pair P L) (r : Deck G.val × Slot) : ContDiffAt ℝ 1 (fun z => Q.read r (u z)) x := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨v,hv,hva,hn⟩ := Q.local_normalized ha
  apply (test_regular (hv r.1) r.2).congr_of_eventuallyEq
  filter_upwards [hn,he] with z hz hz'
  have he' : Q.normalizedRep (u z) = v z :=
    actual_marked_fricke_pair_normalized_unique Q.a Q.b _ _
      (Q.normalized (u z)).choose_spec.2 hz
      ((Q.normalized (u z)).choose_spec.1.trans ((hva z).trans hz').symm)
  rw [Pair.read,he']

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
