import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTorusDeck
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourPullback

/-! Every smooth one-cuff comparison reduces to one lift, with the actual sign. -/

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

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr

variable (F₀ : ClassicalFNCoordinates (actualWPPants g n hr) L)
  {M₀ : WPSource.GeometricMarkingGroup (actualWPPeripheral g n hr)}
  (C₀ : BorderedWP.InversePrecompositionAction (actualWPPeripheral g n hr) L M₀)

theorem single_cuff_invariant (hd : d₀ = 1)
    {q : V → BorderedWP.MarkedClass (P₀) L} (hq : Represented q x)
    (b : MappingClass (P₀) M₀) (v w : V) :
    cuffPairing (sectionFN F₀ (zero_is_section (intrinsicFN F₀)))
      (BorderedWP.move (P₀) L C₀ b ∘ q) x v w = cuffPairing (intrinsicFN F₀) q x v w := by
  have h : (g = 0 ∧ n = 4) ∨ (g = 1 ∧ n = 1) := by unfold WP.dimension at hd; omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact four_cuff_invariant F₀ C₀ hq b v w
  exact torus_cuff_invariant F₀ C₀ hq b v w

theorem single_pullback (hd : d₀ = 1) (J : Identification g C₀) (α : Idx → V → Alt d₀ 2)
    (h : ∀ i, ∀ y ∈ smoothOpen hr i, ∃ q : V → BorderedWP.MarkedClass (P₀) L,
      ∀ᶠ z in 𝓝 y, Represented q z ∧
        (∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
          BorderedWP.forgetMarking (P₀) L (q z)) ∧
        ∀ v w : V, α i z ![v, w] = cuffPairing (intrinsicFN F₀) q z v w) :
    CuffPullback (hr := hr) (sectionFN F₀ (zero_is_section (intrinsicFN F₀))) J α := by
  intro i y hy
  obtain ⟨q, hq⟩ := h i y hy
  refine ⟨q, hq.self_of_nhds.1.continuous, hq.mono fun _ hz => hz.2.1, fun b => ?_⟩
  filter_upwards [hq] with z hz v w
  exact (hz.2.2 v w).trans (single_cuff_invariant F₀ C₀ hd hz.1 b v w).symm

local notation "C₁" => actualBorderedInversePrecompositionAction (P₀) 0
  (actualGeometricMarkingGroup (P₀))
local notation "F₁" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

theorem single_cuff_class (hd : d₀ = 1) (J : Identification g (C₁))
    {c : DegreeTwo hr} (α : Idx → V → Alt d₀ 2) (hc : RepresentsCurrent hr c α)
    (h : ∀ i, ∀ y ∈ smoothOpen hr i, ∃ q : V → BorderedWP.MarkedClass (P₀) 0,
      ∀ᶠ z in 𝓝 y, Represented q z ∧
        (∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
          BorderedWP.forgetMarking (P₀) 0 (q z)) ∧
        ∀ v w : V, α i z ![v, w] = cuffPairing (intrinsicFN (F₁)) q z v w) :
    CuffClass hr c :=
  ⟨_, zero_is_section (intrinsicFN (F₁)), J, α, single_pullback (F₁) (C₁) hd J α h, hc⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
