import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTraceRatio

/-! Pointwise differentiability of squared traces controls both normalized probes. -/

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
open WP.Geometry.HyperbolicModel.Axial.Classification

variable {v : E → BorderedWP.MarkedRepresentation P L}

def SmoothTraces (v : E → Raw) (p : E) : Prop :=
  ∀ a : Word, ContDiffAt ℝ 1 (fun z => traceSquare ((v z).val.hom a)) p

theorem traces_of_lifts (h : ∀ (a : Word) (A : E → SL₂),
    (∀ᶠ z in 𝓝 p, proj (A z) = (v z).val.hom a) →
      AnalyticAt ℝ (fun z => tr(A z) ^ 2) p) : SmoothTraces v p := by
  intro a
  choose A hA using fun z => QuotientGroup.mk_surjective ((v z).val.hom a)
  apply (h a A (Eventually.of_forall hA)).contDiffAt.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [← show proj (A z) = (v z).val.hom a from hA z, trace_project]

open WP.V5.Spectral.PantsConjugacyProof

theorem trace_same_class (u v : Raw) (he : toMarkedClass u = toMarkedClass v) (a : Word) :
    traceSquare (v.val.hom a) = traceSquare (u.val.hom a) := by
  obtain ⟨d, hd⟩ := conjugate_of_marked_class_eq u v he
  obtain ⟨A, ha⟩ := QuotientGroup.mk_surjective d⁻¹
  obtain ⟨B, hb⟩ := QuotientGroup.mk_surjective (u.val.hom a)
  have hx : proj (A * B * A⁻¹) = v.val.hom a := by
    rw [map_mul, map_mul, map_inv, show proj A = d⁻¹ from ha, inv_inv,
      show proj B = u.val.hom a from hb, hd]
  rw [← hx, ← show proj B = u.val.hom a from hb, trace_project, trace_project,
    trace_conjugate]

theorem normalized_traces (h : SmoothTraces v p) (Q : Pair P L) :
    SmoothTraces (Q.normalizedRep ∘ BorderedWP.toMarkedClass ∘ v) p := by
  intro a
  apply (h a).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => trace_same_class (v z) _
    (Q.normalized _).choose_spec.1.symm _

theorem probe_smooth_traces (h : SmoothTraces v p) (hl : ContDiffAt ℝ 1 l p)
    (a b c : Word) : ContDiffAt ℝ 1 (fun z => traceProbe (l z) a b c (v z)) p := by
  unfold traceProbe
  refine trace_filter_smooth hl.exp ?_
  intro j
  have he := ((hl.exp.pow j).pow 2).mul (h (b * (a ^ j * c * (a ^ j)⁻¹)))
  apply he.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => by simp only [probeSequence, map_mul, map_pow, map_inv]

include F in
theorem length_smooth_traces (h : SmoothTraces v p) (j : Fin d₀) :
    ContDiffAt ℝ 1 (cuff D j ∘ BorderedWP.toMarkedClass ∘ v) p := by
  choose A hA using fun z => QuotientGroup.mk_surjective ((v z).val.hom (D.axis j).deck)
  have ht (z) : 2 < |tr(A z)| := by
    apply (isAxial_mk_iff _).mp
    rw [hA]
    exact axial F _ _
  have hu : ContDiffAt ℝ 1 (fun z => tr(A z) ^ 2) p := by
    apply (h (D.axis j).deck).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [← show proj (A z) = (v z).val.hom (D.axis j).deck from hA z, trace_project]
  have hh : ContDiffAt ℝ 1 (fun z => |tr(A z)| / 2) p := by
    have hn := abs_pos.mp (zero_lt_two.trans (ht p))
    apply (hu.sqrt (pow_ne_zero _ hn)).div_const 2 |>.congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by simp only [Real.sqrt_sq_eq_abs]
  have hg : |tr(A p)| / 2 ∈ Ioi (1 : ℝ) := by
    rw [mem_Ioi]
    linarith only [ht p]
  apply ((contDiffAt_const (c := (2 : ℝ))).mul ((Real.contDiffAt_arcosh hg).comp
    (f := fun z => |tr(A z)| / 2) p hh)).congr_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  rw [Function.comp_apply, Function.comp_apply, ← chart_length F, F.actualLength, ← hA]
  exact translationLength_eq_arcosh _ (ht z)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
