import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiagonalPeriods

/-! Recover the complex period relation solely from measured derivatives on the real slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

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

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)

local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {l : Fin (WP.dimension g n) → RealModel (WP.dimension g n) → ℝ}



def measuredD (l : I₀ → V → ℝ) (x v : V) (j : I₀) : ℂ :=
  ⟨dir v (l j) x / 2, -dir (J₀ v) (l j) x / 2⟩

def RealPeriods (l t : I₀ → V → ℝ) (x : V) : Prop :=
  ∃ (R : I₀ → I₀ → ℝ) (k : ℕ) (Q : Fin k → I₀ → ℝ),
    (∀ i j, R i j = R j i) ∧
    (∀ v, v ≠ 0 → ∃ a, projectPeriods Q (measuredD t x v) a ≠ 0) ∧
    ∀ v, measuredD l x v = coupled (periodMatrix R Q) (measuredD t x v)

theorem measured_period {p : I₀ → Z → ℂ} (hp : ∀ j, ContDiffAt ℂ ∞ (p j) (Δ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ j, p j (Δ y) = (l j y : ℂ)) (v : V) :
    periodD p (Δ x) (c₀ v) = measuredD l x v := by
  funext j
  obtain ⟨ha,hb⟩ := real_jet (hp j) (he.mono fun _ hy => hy j) v
  change firstPart (p j) x v = _
  apply Complex.ext
  · simp only [measuredD,ha]; ring
  simp only [measuredD,hb]
  ring

theorem frame_of_measured {p : I₀ → Z → ℂ} {t : I₀ → V → ℝ}
    (hp : ∀ j, ContDiffAt ℂ ∞ (p j) (Δ x)) (ht : ∀ j, ContDiffAt ℂ ∞ (T j) (Δ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ j, p j (Δ y) = (l j y : ℂ) ∧ T j (Δ y) = (t j y : ℂ))
    (h : RealPeriods l t x) : PeriodFrame p T (Δ x) := by
  obtain ⟨R,k,Q,hR,hQ,hK⟩ := h
  have h₁ := measured_period hp (he.mono fun _ hy j => (hy j).1)
  have h₂ := measured_period ht (he.mono fun _ hy j => (hy j).2)
  refine ⟨R,k,Q,hR,?_,?_⟩
  · intro u hu
    obtain ⟨v,rfl⟩ := (c₀).surjective u
    rw [h₂]
    exact hQ v ((c₀).map_ne_zero_iff.mp hu)
  intro u
  obtain ⟨v,rfl⟩ := (c₀).surjective u
  rw [h₁,h₂,hK v]


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
