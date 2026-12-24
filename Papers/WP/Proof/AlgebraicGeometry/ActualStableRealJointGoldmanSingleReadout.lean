import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSignedTwists

/-! One represented chart suffices for the positive potential and all its marking translates. -/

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

open SmoothCurves
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr

variable (F₀ : ClassicalFNCoordinates (actualWPPants g n hr) L)
  {M₀ : WPSource.GeometricMarkingGroup (actualWPPeripheral g n hr)}
  (C₀ : BorderedWP.InversePrecompositionAction (actualWPPeripheral g n hr) L M₀)

def SingleReadout (J : Identification g C₀) (f : Idx → V → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ q : V → BorderedWP.MarkedClass (P₀) L,
    ∀ᶠ z in 𝓝 y, Represented q z ∧
      (∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
        BorderedWP.forgetMarking (P₀) L (q z)) ∧
      RatioReadout (intrinsicFN F₀) (f i) q z

theorem single_ratio_potentials (hd : d₀ = 1) (J : Identification g C₀)
    {f : Idx → V → ℝ} (ha : SingleReadout F₀ C₀ J f) (hf : InvariantDifference hr L f) :
    ∃ N : Scalar hr L, J.ByPotentials hr (intrinsicFN F₀) N ∧
      (∀ i, ∀ y ∈ smoothOpen hr i, N.Positive i y) ∧
      ∀ i, ∀ y ∈ smoothOpen hr i, N.value i y = f i y := by
  obtain ⟨H, hH, _⟩ := descend_weight J hf
  have he (i) (y) (hy : y ∈ smoothOpen hr i) : corrected hr J H i =ᶠ[𝓝 y] f i :=
    ((smooth_open hr i).eventually_mem hy).mono fun _ hz => hH i _ hz
  let B := intrinsicFN F₀
  let N : Scalar hr L :=
    { value := corrected hr J H
      transform := corrected_jump J H
      smooth := by
        intro i y hy
        obtain ⟨q, hq⟩ := ha i y hy
        exact (intrinsic_smooth_weight B
          (ratio_readout B hq.self_of_nhds.2.2)).congr_of_eventuallyEq (he i y hy) }
  have hp (i) (y) (hy : y ∈ smoothOpen hr i) : N.Positive i y := by
    obtain ⟨q, hq⟩ := ha i y hy
    exact (ratio_equations B (N := N) hy hq.self_of_nhds.2.2 (he i y hy)).1
  refine ⟨N, ?_, hp, hH⟩
  intro i y hy
  obtain ⟨q, hq⟩ := ha i y hy
  refine ⟨q, hq.self_of_nhds.1.continuous, hq.mono fun _ hz => hz.2.1, fun b => ?_⟩
  filter_upwards [hq, (smooth_open hr i).eventually_mem hy] with z hz hs
  refine twist_signed_cuffs B (intrinsic_regular F₀ (hz.1.move C₀ b)) (hp i z hs) ?_
  intro v w
  rw [← cuff_zero_origin F₀]
  refine Eq.trans ?_ (single_cuff_invariant F₀ C₀ hd hz.1 b v w).symm
  exact calibrated_levi B hs hz.2.2 (he i z hs) v w

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
