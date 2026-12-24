import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanDiagonalSquare

/-! Use positivity of entry squares to build a common domain for both logarithm branches. -/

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



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


local notation "up" => ((0,1,0,1) : Slot)
variable {Q R : Pair P L}


theorem real_periods_congr {l t r : I₀ → V → ℝ} (h : RealPeriods l t x)
    (he : ∀ᶠ y in 𝓝 x, ∀ j, r j y = t j y) : RealPeriods l r x := by
  have hv (v : V) : measuredD r x v = measuredD t x v := by
    funext j
    have ht : r j =ᶠ[𝓝 x] t j := he.mono fun _ hy => hy j
    simp only [measuredD,dir,ht.fderiv_eq (𝕜 := ℝ)]
  simp only [RealPeriods,hv]
  exact h

theorem entry_germ {f : Z → ℂ} {z : Z} {r : ℝ} (h : AnalyticAt ℂ f z)
    (he : f z = (r : ℂ)) (hr : 0 < r) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℂ ∞ (complexLength f) y ∧ ContDiffAt ℂ ∞ (complexAngle f) y := by
  have hv : f z ∈ Complex.slitPlane := by rwa [he,Complex.ofReal_mem_slitPlane]
  filter_upwards [h.eventually_analyticAt,h.continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem hv)] with y hy hs
  have hd : ContDiffAt ℂ ∞ (complexLength f) y :=
    (Complex.contDiffAt_log hs).comp y hy.contDiffAt
  exact ⟨hd,hd.div_const 2⟩

include F in
theorem entry_window {a b : I₀ → Pair P L} {s t : I₀ → Z → ℂ} {q : Model d₀ → ℂ}
    (h : ∀ j, Around D j (a j) (b j))
    (hs : ∀ j, AnalyticAt ℂ (s j) (Δ x)) (ht : ∀ j, AnalyticAt ℂ (t j) (Δ x))
    (hq : AnalyticAt ℂ q (Δ x).2)
    (he : ∀ j, s j (Δ x) = (axisSquare (a j) (m x) : ℂ) ∧
      t j (Δ x) = (upperSquare (a j) (b j) (m x) : ℂ)) :
    ∃ (U W : Set (Model d₀)), Convex ℝ U ∧ IsOpen U ∧ IsOpen W ∧ Δ x ∈ U ×ˢ W ∧
      (∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (complexLength (s j)) y) ∧
      (∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (complexAngle (t j)) y) ∧
      (∀ y ∈ W, ContDiffAt ℂ ∞ q y) := by
  have hv : ∀ᶠ y in 𝓝 (Δ x), ∀ j, ContDiffAt ℂ ∞ (complexLength (s j)) y ∧
      ContDiffAt ℂ ∞ (complexAngle (t j)) y := by
    apply eventually_all.mpr
    intro j
    have ha : 0 < axisSquare (a j) (m x) := by
      rw [axis_exp F (h j).1.2.1]
      exact Real.exp_pos _
    filter_upwards [entry_germ (hs j) (he j).1 ha,
      entry_germ (ht j) (he j).2 (upper_square_pos (h j).1.1 _)] with z h₁ h₂
    exact ⟨h₁.1,h₂.2⟩
  obtain ⟨r,hr',hr⟩ := Metric.eventually_nhds_iff.mp hv
  obtain ⟨ρ,hρ',hρ⟩ := Metric.eventually_nhds_iff.mp hq.eventually_analyticAt
  let U := Metric.ball (Δ x).1 r
  let W := Metric.ball (Δ x).2 (min r ρ)
  have hb (y : Z) (hy : y ∈ U ×ˢ W) : dist y (Δ x) < r := by
    rw [Prod.dist_eq]
    exact max_lt hy.1 (lt_min_iff.mp hy.2).1
  exact ⟨U,W,convex_ball _ _,Metric.isOpen_ball,Metric.isOpen_ball,
    ⟨Metric.mem_ball_self hr',Metric.mem_ball_self (lt_min hr' hρ')⟩,
    fun y hy j => (hr (hb y hy) j).1,fun y hy j => (hr (hb y hy) j).2,
    fun _ hy => (hρ (lt_min_iff.mp hy).2).contDiffAt⟩

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
