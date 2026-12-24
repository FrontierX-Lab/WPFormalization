import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyEntries

/-! Local regular lifts to SL₂ and intrinsic regularity of cuff lengths. -/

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

def proj : SL₂ →* PSL2 := QuotientGroup.mk' _

def Liftable (u : E → PSL2) (x : E) :=
  ∃ A : E → SL₂, Entries A x ∧ ∀ᶠ z in 𝓝 x, proj (A z) = u z

namespace Liftable
variable {u v : E → PSL2} {x : E}

theorem const (c : PSL2) : Liftable (fun _ => c) x := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective c
  exact ⟨_,Entries.const A,Eventually.of_forall fun _ => hA⟩

theorem comp (h : Liftable u x) {a : H → E} {y : H} (ha : ContDiffAt ℝ 1 a y)
    (he : a y = x) : Liftable (u ∘ a) y := by
  subst x
  obtain ⟨A,hA,hf⟩ := h
  exact ⟨A ∘ a,hA.comp ha rfl,ha.continuousAt.eventually hf⟩

theorem congr (h : Liftable u x) (he : u =ᶠ[𝓝 x] v) : Liftable v x := by
  obtain ⟨A,hA,hf⟩ := h
  exact ⟨A,hA,(hf.and he).mono fun _ hz => hz.1.trans hz.2⟩

theorem mul (h : Liftable u x) (h' : Liftable v x) : Liftable (fun z => u z * v z) x := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨B,hB,hg⟩ := h'
  refine ⟨_,hA.mul hB,?_⟩
  filter_upwards [hf,hg] with z ha hb
  rw [map_mul,ha,hb]

theorem inv (h : Liftable u x) : Liftable (fun z => (u z)⁻¹) x := by
  obtain ⟨A,hA,hf⟩ := h
  refine ⟨_,hA.inv,?_⟩
  filter_upwards [hf] with z ha
  rw [map_inv,ha]

theorem positive (h : Liftable u x) (hx : IsAxial (u x)) :
    ∃ A : E → SL₂, Entries A x ∧ 2 < Matrix.trace (A x).val ∧
      ∀ᶠ z in 𝓝 x, proj (A z) = u z := by
  obtain ⟨A,hA,hf⟩ := h
  rw [← hf.self_of_nhds] at hx
  have ht := (isAxial_mk_iff (A x)).mp hx
  rcases lt_abs.mp ht with ha | ha
  · exact ⟨A,hA,ha,hf⟩
  refine ⟨_,hA.neg,?_,hf.mono fun z hz => (projective_class_neg_eq _).trans hz⟩
  rw [Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg]
  linarith

theorem length (h : Liftable u x) (hx : IsAxial (u x)) :
    ContDiffAt ℝ 1 (fun z => physicalLength (u z)) x := by
  obtain ⟨A,hA,ht,hf⟩ := h.positive hx
  have hs : 2 < |Matrix.trace (A x).val| := ht.trans_le (le_abs_self _)
  apply (hA.length hs).congr_of_eventuallyEq
  filter_upwards [hf,hA.trace.continuousAt.eventually (lt_mem_nhds ht)] with z hz ht'
  rw [← hz]
  exact translationLength_eq_arcosh _ (ht'.trans_le (le_abs_self _))

end Liftable

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
