import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleIsotropic

/-! Build the complex generating function by integrating on the horizontal slice. -/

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


def actionIntegral (a : Model d₀) (p t : I₀ → Z → ℂ) (q : Model d₀ → ℂ) (z : Z) :=
  radialAction a (horizontalForm p t) z + q z.2

theorem actionIntegral_smooth {U W : Set (Model d₀)} {a : Model d₀}
    {p : I₀ → Z → ℂ} {q : Model d₀ → ℂ} {z : Z}
    (hu : Convex ℝ U) (ho : IsOpen U) (hw : IsOpen W) (ha : a ∈ U)
    (hp : ∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (p j) y)
    (ht : ∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (T j) y)
    (hq : ∀ y ∈ W, ContDiffAt ℂ ∞ q y) (hz : z ∈ U ×ˢ W) :
    ContDiffAt ℂ ∞ (actionIntegral a p T q) z := by
  have hs := radial_smooth hu ho hw ha hz.1 hz.2
    (fun y hy => horizontal_smooth (hp y hy) (ht y hy))
  exact hs.add ((hq _ hz.2).comp z contDiffAt_snd)

theorem actionIntegral_derivative {U W : Set (Model d₀)} {a : Model d₀}
    {p : I₀ → Z → ℂ} {q : Model d₀ → ℂ} {z : Z}
    (hu : Convex ℝ U) (ho : IsOpen U) (hw : IsOpen W) (ha : a ∈ U)
    (hp : ∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (p j) y)
    (ht : ∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (T j) y)
    (hq : ∀ y ∈ W, ContDiffAt ℂ ∞ q y) (hi : Isotropic p T U W) (hz : z ∈ U ×ˢ W)
    (v : Model d₀) : fderiv ℂ (actionIntegral a p T q) z (v,0) =
      ∑ j, p j z * fderiv ℂ (T j) z (v,0) := by
  have hs (y) (hy : y ∈ U ×ˢ W) := horizontal_smooth (hp y hy) (ht y hy)
  have h₁ := (radial_smooth hu ho hw ha hz.1 hz.2 hs).differentiableAt (by simp)
  have h₂ := (hq _ hz.2).differentiableAt (by simp)
  have hd := h₁.hasFDerivAt.add (h₂.hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℂ (Model d₀) (Model d₀)).hasFDerivAt)
  have he := congrArg (fun D : Z →L[ℂ] ℂ => D (v,0)) hd.fderiv
  have hz₀ : ContinuousLinearMap.snd ℂ (Model d₀) (Model d₀) (v,0) = 0 := rfl
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,hz₀,
    map_zero,add_zero] at he
  exact he.trans ((radial_first hu ho hw ha hz.1 hz.2 hs (slices_closed hp ht hi) v).trans
    (canonical_apply p T z (v,0)))

def ActionReadout (f : V → ℝ) (l : I₀ → V → ℝ) (T : I₀ → Z → ℂ) (x : V) : Prop :=
  ∃ (U W : Set (Model d₀)) (a : Model d₀) (p : I₀ → Z → ℂ) (q : Model d₀ → ℂ),
    Convex ℝ U ∧ IsOpen U ∧ IsOpen W ∧ a ∈ U ∧ Δ x ∈ U ×ˢ W ∧
    (∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (p j) y) ∧
    (∀ y ∈ U ×ˢ W, ∀ j, ContDiffAt ℂ ∞ (T j) y) ∧
    (∀ y ∈ W, ContDiffAt ℂ ∞ q y) ∧ Isotropic p T U W ∧
    ∀ᶠ y in 𝓝 x, (∀ j, p j (Δ y) = (l j y : ℂ) ∧ imagPart (T j) y = 0) ∧
      f y = 4 * π * (actionIntegral a p T q (Δ y)).im

theorem generated_of_readout {f : V → ℝ} (h : ActionReadout f l T x) :
    ∃ A, Generated f l T A x := by
  obtain ⟨U,W,a,p,q,hu,ho,hw,ha,hx,hp,ht,hq,hi,he⟩ := h
  refine ⟨actionIntegral a p T q,?_⟩
  filter_upwards [he,(Δ).continuous.continuousAt.eventually
    ((ho.prod hw).eventually_mem hx)] with y hr hy
  refine ⟨actionIntegral_smooth hu ho hw ha hp ht hq hy,
    fun j => ⟨ht _ hy j,(hr.1 j).2⟩,fun v => ?_,hr.2⟩
  rw [firstPart,actionIntegral_derivative hu ho hw ha hp ht hq hi hy]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hr.1 j).1]
  rfl


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
