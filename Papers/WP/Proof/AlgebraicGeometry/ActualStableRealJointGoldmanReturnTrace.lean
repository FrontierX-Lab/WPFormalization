import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourReadout

/-! An adapted loop trinion with one peripheral generator and an oriented return waist. -/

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

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

local notation "SL₂" => SL(2, ℝ)
local notation "mD" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "up" => ((0, 1, 0, 1) : Slot)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {l t : E → ℝ} {B : E → SL(2, ℝ)}

open WP.Geometry.HyperbolicCollar
open FreeGroup (of)

variable {K : Subgroup (Deck G.val)} (T : FreeGroup Bool ≃* K)
    {v : E → BorderedWP.MarkedRepresentation P L} {a r : Deck G.val}
local notation "aT" => Subtype.val (T (of false))
local notation "bT" => Subtype.val (T (of true))

theorem return_basis {H : Type} [Group H] {u w : H} (h : freePair u w) :
    ∃ B : FreeGroup Bool ≃* H, B (of false) = u ∧ B (of true) = u⁻¹ * w := by
  let f : FreeGroup Bool →* H := FreeGroup.lift fun i => if i then u⁻¹ * w else u
  have h₀ : f (of false) = u := by simp [f]
  have h₁ : f (of true) = u⁻¹ * w := by simp [f]
  obtain ⟨k, hx, hy⟩ := (h (FreeGroup Bool) (of false) (of false * of true)).exists
  have hl : k.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (_ | _)
    · exact (congrArg k h₀).trans hx
    rw [MonoidHom.comp_apply, h₁, map_mul, map_inv, hx, hy, inv_mul_cancel_left]
    rfl
  have hr : f.comp k = MonoidHom.id _ := by
    refine (h _ u w).unique ⟨(congrArg f hx).trans h₀, ?_⟩ ⟨rfl, rfl⟩
    rw [MonoidHom.comp_apply, hy, map_mul, h₀, h₁, mul_inv_cancel_left]
  exact ⟨MulEquiv.ofBijective f ⟨(show Function.LeftInverse k f from
    fun x => DFunLike.congr_fun hl x).injective, (show Function.RightInverse k f from
    fun x => DFunLike.congr_fun hr x).surjective⟩, h₀, h₁⟩

theorem return_trace (hc : ContinuousAt B p) (hl : ContDiffAt ℝ 1 l p)
    (he : ∀ z, IsConj (proj (mD (l z))) (proj (B z))) :
    ContDiffAt ℝ 1 (fun z => tr(B z)) p := by
  have h (z) : |tr(B z)| = tr(mD (l z)) := by
    obtain ⟨d, hd⟩ := isConj_iff.mp (he z)
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective d
    rw [abs_trace_eq_of_projective_eq (B z) (A * mD (l z) * A⁻¹) ?_, trace_conjugate,
      trace_diagonal, abs_of_pos (mul_pos zero_lt_two (Real.cosh_pos _))]
    change proj (B z) = proj _
    rw [map_mul, map_mul, map_inv, show proj A = d from hA]
    exact hd.symm
  have hs : ContDiffAt ℝ 1 (fun z => |tr(B z)|) p :=
    (Entries.diag hl).trace.congr_of_eventuallyEq (Eventually.of_forall h)
  have ht : ContinuousAt (fun z => tr(B z)) p :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace.continuousAt.comp hc
  have hn : tr(B p) ≠ 0 := abs_pos.mp (by
    rw [h, trace_diagonal]
    exact mul_pos zero_lt_two (Real.cosh_pos _))
  rcases lt_or_gt_of_ne hn with hn | hn
  · apply hs.neg.congr_of_eventuallyEq
    filter_upwards [ht.eventually (gt_mem_nhds hn)] with z hz
    exact (neg_neg _).symm.trans (congrArg Neg.neg (abs_of_neg hz).symm)
  apply hs.congr_of_eventuallyEq
  exact (ht.eventually (lt_mem_nhds hn)).mono fun _ hz => (abs_of_pos hz).symm

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
