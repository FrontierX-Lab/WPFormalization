import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourInvariant

/-! The four-point cusp class needs only a single represented lift in each smooth chart. -/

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

open Leading.Fixed Leading.Fixed.Full

variable {L₄ : Fin 4 → ℝ} {E : fourSurface.Decomposition}
  (F₄ : ClassicalFNCoordinates E L₄) {M₄ : WPSource.GeometricMarkingGroup fourSurface.P}
  {C₄ : BorderedWP.InversePrecompositionAction fourSurface.P L₄ M₄}
  {h₄ : 2 < 2 * 0 + 4}

local notation "Y" => BorderedWP.MarkedClass fourSurface.P L₄
local notation "T" => RealModel 1
local notation "A" => Index (families h₄)

theorem four_pullback (J : Identification 0 C₄) (α : A → T → Alt 1 2)
    (h : ∀ i, ∀ x ∈ smoothOpen h₄ i, ∃ m : T → Y, ∀ᶠ z in 𝓝 x,
      Represented m z ∧
      (∃ h, J.proj ((domains h₄).curve i (complexify _ z)) h =
        BorderedWP.forgetMarking fourSurface.P L₄ (m z)) ∧
      ∀ v w : T, α i z ![v, w] = cuffPairing (intrinsicFN F₄) m z v w) :
    CuffPullback (hr := h₄) (sectionFN F₄ (zero_is_section (intrinsicFN F₄))) J α := by
  intro i x hx
  obtain ⟨m, hm⟩ := h i x hx
  refine ⟨m, hm.self_of_nhds.1.continuous, hm.mono fun _ hz => hz.2.1, fun b => ?_⟩
  filter_upwards [hm] with z hz v w
  exact (hz.2.2 v w).trans (four_cuff_invariant F₄ C₄ hz.1 b v w).symm

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
