import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedResidues
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffClass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleIntegral

/-! Lift every re-marked physical twist through one intrinsic Fenchel–Nielsen inverse. -/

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

theorem intrinsic_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → X₀} {z : E} (ha : Represented a z) :
    ContDiffAt ℝ 1 (coords (intrinsicFN F) ∘ a) z := by
  have hl : ContDiffAt ℝ 1 (fun t => ((intrinsicFN F).chart (a t)).val.1) z := by
    apply contDiffAt_pi.mpr
    intro i
    have he : (fun t => ((intrinsicFN F).chart (a t)).val.1 i) = cuff D i ∘ a :=
      funext fun t => chart_length (intrinsicFN F) (a t) i
    rw [he]
    exact ha.cuff_regular F i
  have ht : ContDiffAt ℝ 1 (fun t => ((intrinsicFN F).chart (a t)).val.2) z := by
    apply contDiffAt_pi.mpr
    intro i
    let Q := leftProbe F i
    let R := rightProbe F i
    have he : R.a = Q.a := (probes_around F i).1.1
    exact ((ha.observation Q (R.b, (0, 1, 0, 1))).log
      (upper_square_pos he (a z)).ne').div_const 2
  exact split_smooth hl ht

theorem marked_twist_lift (b : MappingClass P M) (hm : Represented m x)
    (hf : Function.Injective (fderiv ℝ (coords (intrinsicFN F) ∘ m) x)) (j : Fin d₀) :
    let q := BorderedWP.move P L C b ∘ m
    ∃ γ : ℝ → V, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧
      ∀ᶠ t in 𝓝 0, Moves D j (q x) (q (γ t)) t := by
  let _ := C.action
  let q := BorderedWP.move P L C b ∘ m
  let r := rep (q x)
  let p := BorderedWP.toMarkedClass ∘ Holonomy.turn F r j
  let w := BorderedWP.move P L C b⁻¹ ∘ p
  let c := coords (intrinsicFN F)
  have hp : Represented p 0 :=
    ⟨_, turn_regular F r j, Eventually.of_forall fun _ => rfl⟩
  have hs : ContDiffAt ℝ 1 (c ∘ w) 0 := intrinsic_regular F (hp.move C b⁻¹)
  have he : p 0 = q x := by
    rw [show p 0 = BorderedWP.toMarkedClass r from
      congrArg BorderedWP.toMarkedClass (turn_zero F r j)]
    exact rep_class _
  have hw : w 0 = m x := by
    change b⁻¹ • p 0 = _
    rw [he]
    exact inv_smul_smul b (m x)
  obtain ⟨k, hk, h₁, h₂⟩ := local_inverse_rank (intrinsic_regular F hm) hf
  have h₀ : (c ∘ w) 0 = (c ∘ m) x := congrArg c hw
  rw [← h₀] at hk
  refine ⟨k ∘ c ∘ w, ?_, hk.comp 0 hs, ?_⟩
  · change k ((c ∘ w) 0) = x
    rw [h₀]
    exact h₁.self_of_nhds
  have hc := hs.continuousAt.tendsto
  rw [h₀] at hc
  filter_upwards [hc.eventually h₂] with t ht
  have hz : m (k (c (w t))) = w t := (coords_measurable (intrinsicFN F)).injective ht
  have hz' : q (k (c (w t))) = p t := by
    change b • m (k (c (w t))) = _
    rw [hz]
    exact smul_inv_smul b (p t)
  change Moves D j (q x) (q (k (c (w t)))) t
  rw [hz', ← show BorderedWP.toMarkedClass r = q x from rep_class _]
  exact turn_moves F r j t

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
