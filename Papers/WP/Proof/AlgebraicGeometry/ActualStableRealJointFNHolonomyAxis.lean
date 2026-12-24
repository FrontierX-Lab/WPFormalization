import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyEigenframe

/-! A regular physical diagonal frame for each moving holonomy. -/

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

theorem Liftable.frame {u : E → PSL2} {x : E} (h : Liftable u x) (hx : IsAxial (u x)) :
    ∃ Q : E → SL₂, Entries Q x ∧ ∀ᶠ z in 𝓝 x, 0 < physicalLength (u z) ∧
      u z = physicalAxisTranslation (Q z) (physicalLength (u z)) := by
  obtain ⟨A,hA,ht,hf⟩ := h.positive hx
  obtain ⟨Q,hQ,he⟩ := upper_axial_frame hA ht
  refine ⟨Q,hQ,?_⟩
  filter_upwards [hf,hA.trace.continuousAt.eventually (lt_mem_nhds ht),he] with z hz ht' hs
  have hL : physicalLength (u z) = traceLength (A z) := by
    rw [← hz]
    exact translationLength_eq_arcosh _ (ht'.trans_le (le_abs_self _))
  rw [hL]
  exact ⟨hs.1,hz.symm.trans (congrArg proj hs.2)⟩

theorem axial_of_frame (w : PSL2) (p : SL₂) (hl : 0 < physicalLength w)
    (he : w = physicalAxisTranslation p (physicalLength w)) : IsAxial w := by
  have h : IsAxial (proj p * proj (axialDiagonal (physicalLength w)) * (proj p)⁻¹) :=
    SupportConjugation.isAxial_conjugate _ _ (isAxial_actual_positive_diagonal _ hl)
  rw [← map_inv,← map_mul,← map_mul] at h
  exact he.symm ▸ h

include F in
theorem axial (a : Raw) (i : Fin d₀) : IsAxial (a.val.hom (D.axis i).deck) := by
  obtain ⟨_,⟨p,h|⟨_,_,h⟩⟩,_⟩ := F.physicalTwists a i 0
  · exact axial_of_frame _ p h.2.1.1 h.2.1.2
  · exact axial_of_frame _ p h.1.1 h.1.2

def Regular (u : E → Raw) (x : E) :=
  ∀ b : Deck G.val, Liftable (fun z => (u z).val.hom b) x

theorem Regular.comp {u : E → Raw} {x : E} (h : Regular u x) {a : H → E} {y : H}
    (ha : ContDiffAt ℝ 1 a y) (he : a y = x) : Regular (u ∘ a) y :=
  fun b => (h b).comp ha he

include F in
theorem Regular.axis {u : E → Raw} {x : E} (h : Regular u x) (i : Fin d₀) :
    ∃ Q : E → SL₂, Entries Q x ∧
      ∀ᶠ z in 𝓝 x, NormalizesImageAxis (u z).val (D.axis i).deck (Q z) :=
  (h _).frame (axial F _ i)

theorem axis_move {u : E → SL₂} {x : E} (hu : Entries u x) {t : E → ℝ}
    (ht : ContDiffAt ℝ 1 t x) :
    Liftable (fun z => physicalAxisTranslation (u z) (t z)) x :=
  ⟨_,(hu.mul (Entries.diag ht)).mul hu.inv,Eventually.of_forall fun _ => rfl⟩

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
