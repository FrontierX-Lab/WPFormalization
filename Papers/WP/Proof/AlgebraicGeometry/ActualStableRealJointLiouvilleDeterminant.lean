import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleSmooth

/-! Recover the closed scalar potential directly from determinant norms and local symbols. -/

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

def DeterminantNorm (W : Idx → Model d₀ → ℝ) : Prop :=
  (∀ i z, z ∈ (U₀).chart i → 0 < W i z) ∧
  ∀ (a : Arrow (comparisons hr)) (z : Model d₀), z ∈ (U₀).overlap a →
    W ((U₀).source a) z = Complex.normSq ((detLine R₀ (frames hr)).changeFrame a z) *
      W ((U₀).target a) ((U₀).arrow a z)

def LocalSymbols (W : Idx → Model d₀ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ smoothOpen hr i, Nonempty (Relative.Symbol (Real.log ∘ W i) (c₀ x))

variable {hr} {W : Index (families hr) → Model (WP.dimension g n) → ℝ}

theorem norm_transform (h : DeterminantNorm hr W)
    (a : Arrow (comparisons hr)) (z : Model d₀) (hz : z ∈ (U₀).overlap a) :
    Real.log (W ((U₀).source a) z) =
      Real.log (W ((U₀).target a) ((U₀).arrow a z)) +
        normJump hr (detLine R₀ (frames hr)) a z := by
  rw [h.2 a z hz,Real.log_mul,add_comm]
  · rfl
  · exact (Complex.normSq_pos.mpr
      ((SmoothCurves.line hr (detLine R₀ (frames hr))).nonzero _ _ hz)).ne'
  · exact (h.1 _ _ ((U₀).mapsTo a hz)).ne'

def determinantScalar (h : DeterminantNorm hr W) (hs : LocalSymbols hr W) :
    Scalar hr (fun _ => 0) where
  value i x := 2 * π ^ 2 * Real.log (W i (c₀ x))
  smooth i x hx := by
    obtain ⟨S⟩ := hs i x hx
    exact contDiffAt_const.mul ((symbol_smooth S).comp x ((c₀).contDiff.contDiffAt))
  transform a z hz := by
    simp only [ContinuousLinearEquiv.apply_symm_apply,norm_transform h a z hz,SmoothCurves.jump]
    simp [mul_add]

theorem scalar_weight (h : DeterminantNorm hr W) (hs : LocalSymbols hr W) (i : Idx) :
    weight (determinantScalar h hs) i = Real.log ∘ W i := by
  funext z
  have hn : 2 * π ^ 2 ≠ 0 := by positivity
  dsimp only [weight,determinantScalar,Function.comp_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
