import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleUniformization

/-! Reconstruct the entries of a normalized generator from two traces and its upper entry. -/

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

theorem abs_fixed_smooth {f : E → ℝ} {c : ℝ} (h : ContinuousAt f p) (hc : 0 < c)
    (he : ∀ᶠ z in 𝓝 p, |f z| = c) : ContDiffAt ℝ 1 f p := by
  have hn : f p ≠ 0 := abs_pos.mp (he.self_of_nhds.symm ▸ hc)
  rcases lt_or_gt_of_ne hn with hn | hn
  · refine (contDiffAt_const (c := -c)).congr_of_eventuallyEq ?_
    filter_upwards [he, h.eventually (gt_mem_nhds hn)] with z hz h₀
    rw [abs_of_neg h₀] at hz
    linarith only [hz]
  refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
  filter_upwards [he, h.eventually (lt_mem_nhds hn)] with z hz h₀
  exact (abs_of_pos h₀).symm.trans hz

theorem recover_entries (hl : ContDiffAt ℝ 1 l p) (hne : l p ≠ 0)
    (ha : ContDiffAt ℝ 1 (fun z => tr(B z)) p)
    (hb : ContDiffAt ℝ 1 (fun z => tr(mD (l z) * B z)) p)
    (hc : ContDiffAt ℝ 1 (fun z => B z 0 1) p) (hd : B p 0 1 ≠ 0) : Entries B p := by
  let d (z : E) := Real.exp (l z / 2)
  have hh : ContDiffAt ℝ 1 d p := (hl.div_const 2).exp
  have hi := hh.inv (Real.exp_ne_zero _)
  have hn : d p - (d p)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, show (d p)⁻¹ = Real.exp (-(l p / 2)) from (Real.exp_neg _).symm]
    exact fun h => hne (by linarith only [Real.exp_injective h])
  have h₀ : ContDiffAt ℝ 1 (fun z => B z 0 0) p := by
    apply ((hb.sub (hi.mul ha)).div (hh.sub hi) hn).congr_of_eventuallyEq
    filter_upwards [((hh.sub hi).continuousAt.eventually_ne hn)] with z hz
    apply (eq_div_iff hz).mpr
    simp [d, Matrix.trace_fin_two, WP.Geometry.HyperbolicModel.Axial.diagonal,
      Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n, Matrix.diagonal_apply, Matrix.mul_apply]
    ring
  have h₁ : ContDiffAt ℝ 1 (fun z => B z 1 1) p := by
    apply (ha.sub h₀).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by simp [Matrix.trace_fin_two]
  have h₂ : ContDiffAt ℝ 1 (fun z => B z 1 0) p := by
    apply (((h₀.mul h₁).sub (contDiffAt_const (c := (1 : ℝ)))).div hc hd).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_ne hd] with z hz
    apply (eq_div_iff hz).mpr
    have he := (B z).property
    rw [Matrix.det_fin_two] at he
    linarith only [he]
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact hc
  · exact h₂
  exact h₁

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
