import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTrivialization

/-! Horizontal coordinates differentiate to the required translation and spin jets. -/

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

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℂ → ℂ} {p : ℂ} {q : ℂ → ℂ} {x : E}
    {c : ℝ × ℂ → ℝ}

theorem horizontal_space {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {G : ℝ × ℂ → T} {L : E × ℂ → T}
    (hg : ContDiffAt ℝ ∞ G (0, p)) (hq : DifferentiableAt ℝ q p)
    (hl : DifferentiableAt ℝ L (x, q p))
    (he : ∀ᶠ y in 𝓝 p, temporal G y = L (x, q y)) (w : ℂ) :
    HasDerivAt (spatial G p w) (fderiv ℝ L (x, q p) (ver E (fderiv ℝ q p w))) 0 := by
  have hd := hl.hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜 := ℝ) x p).prodMk hq.hasFDerivAt)
  have hk := hd.congr_of_eventuallyEq he
  have ht := space_time hg w
  rw [hk.fderiv] at ht
  exact ht

theorem horizontal_motion {v : E} {L : E × ℂ → ℂ}
    (hf : ContDiffAt ℝ ∞ F (0, p)) (ht : temporal F p = L (x, q p)) :
    HasDerivAt (fun t : ℝ => (x + t • v, F (t, p))) (v, L (x, q p)) 0 := by
  refine HasDerivAt.prodMk ?_ ?_
  · simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  rw [← ht]
  exact time_derivative (hf.differentiableAt (by simp))

theorem horizontal_angle {L : E × ℂ → ℂ}
    (hc : ContDiffAt ℝ ∞ c (0, p)) (hq : DifferentiableAt ℝ q p)
    (hl : SmoothAt L (x, q p))
    (he : ∀ᶠ y in 𝓝 p, temporal c y = (L (x, q y)).im) (w : ℂ) :
    HasDerivAt (spatial c p w) (rd (ver E (fderiv ℝ q p w)) L (x, q p)).im 0 := by
  rw [rd_im hl]
  exact horizontal_space hc hq
    (L := imaginary L) (Complex.imCLM.differentiableAt.comp _ (hl.differentiableAt (by simp))) he w

def ModelFrame (φ : E × ℂ → ℝ) (x : E) (p : ℂ) (s : ℝ) (A : ℝ × ℂ → SL₂)
    (F : ℝ × ℂ → ℂ) (c : ℝ × ℂ → ℝ) : Prop :=
  ∃ (g l : ℂ → ℂ) (M : Mat), HasDerivAt g (Complex.exp (l (F (s, p)))) (F (s, p)) ∧
    0 < (g (F (s, p))).im ∧ DifferentiableAt ℂ l (F (s, p)) ∧
    (∀ᶠ z in 𝓝 (F (s, p)), φ (x, z) = chartDensity (l z) (g z).im) ∧
    ∀ᶠ y in 𝓝 p, mat A (s, y) = M * chartMatrix g l (F (s, y)) (c (s, y))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem directed_model {φ : E × ℂ → ℝ} {s : ℝ} {A : ℝ × ℂ → SL₂}
    (hF : DifferentiableAt ℝ F (s, p)) (hc : DifferentiableAt ℝ c (s, p))
    (h : ModelFrame φ x p s A F c) (w : ℂ) :
    FrameAt A s p w φ (x, F (s, p)) (spatial F p w s) (c (s, p)) (spatial c p w s) := by
  obtain ⟨g,l,M,hg,hy,hl,hφ,he⟩ := h
  let r := fun t : ℝ => p + t • w
  have hz : r 0 = p := by simp [r]
  have ht : Tendsto r (𝓝 0) (𝓝 p) := by
    have hr : Continuous r := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [hz] using hr.tendsto 0
  refine ⟨g,l,fun t => F (s, r t),fun t => c (s, r t),M,?_,?_,space_derivative hF w,
    space_derivative hc w,?_,?_,?_,?_,ht.eventually he⟩
  all_goals simp only [hz]
  all_goals assumption
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
