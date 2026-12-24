import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleGram

/-! Deduce strict Levi positivity from the periods of the complexified cuff coordinates. -/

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


open scoped ComplexConjugate

theorem rotated_first (A : Z → ℂ) (x v : V) :
    firstPart A x (J₀ v) = Complex.I * firstPart A x v := by
  have he : (c₀ (J₀ v), (0 : Model d₀)) = Complex.I • (c₀ v, (0 : Model d₀)) := by
    ext1
    · exact complex_rotation v
    simp
  rw [firstPart,he,map_smul,smul_eq_mul]
  rfl

theorem real_jet {f : V → ℝ} (hs : ContDiffAt ℂ ∞ A (Δ x))
    (hr : ∀ᶠ z in 𝓝 x, A (Δ z) = (f z : ℂ)) (v : V) :
    dir v f x = 2 * (firstPart A x v).re ∧
      dir (J₀ v) f x = -2 * (firstPart A x v).im := by
  have hf : f =ᶠ[𝓝 x] realPart A := by
    filter_upwards [hr] with z hz
    rw [realPart,hz,Complex.ofReal_re]
  have hi : ∀ᶠ z in 𝓝 x, imagPart A z = 0 := by
    filter_upwards [hr] with z hz
    rw [imagPart,hz,Complex.ofReal_im]
  have he (w) : dir w f x = 2 * (firstPart A x w).re := by
    rw [← diagonal_real (hs.differentiableAt (by simp)) hi w,dir,dir,hf.fderiv_eq]
  refine ⟨he v,?_⟩
  rw [he,rotated_first,Complex.I_mul_re,mul_neg,neg_mul]

theorem gram_levi (hx : x ∈ smoothOpen hr i) (hg : Generated (N.value i) l T A x)
    (hl : ∀ j, DifferentiableAt ℝ (l j) x) {P : I₀ → Z → ℂ}
    (hs : ∀ j, ContDiffAt ℂ ∞ (P j) (Δ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ j, P j (Δ y) = (l j y : ℂ)) (v : V) :
    N.levi i x v (J₀ v) =
      4 * (∑ j, periodD P (Δ x) (c₀ v) j * conj (periodD T (Δ x) (c₀ v) j)).im := by
  rw [levi_generated hx hg hl,Complex.im_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨ha,hb⟩ := real_jet (hs j) (he.mono fun _ hy => hy j) v
  have ht : ∀ᶠ y in 𝓝 x, T j (Δ y) = (realPart (T j) y : ℂ) := by
    filter_upwards [hg] with y hy
    apply Complex.ext
    · rfl
    rw [Complex.ofReal_im]
    exact (hy.2.1 j).2
  obtain ⟨hc,hd⟩ := real_jet (hg.self_of_nhds.2.1 j).1 ht v
  change _ = 4 * (firstPart (P j) x v * conj (firstPart (T j) x v)).im
  rw [ha,hb,hc,hd,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem positive_of_frame (hx : x ∈ smoothOpen hr i) (hg : Generated (N.value i) l T A x)
    (hl : ∀ j, DifferentiableAt ℝ (l j) x) {P : I₀ → Z → ℂ}
    (hs : ∀ j, ContDiffAt ℂ ∞ (P j) (Δ x))
    (he : ∀ᶠ y in 𝓝 x, ∀ j, P j (Δ y) = (l j y : ℂ))
    (h : PeriodFrame P T (Δ x)) : N.Positive i x := by
  intro v hv
  rw [gram_levi hx hg hl hs he]
  exact mul_pos (by norm_num) (framed_positive h ((c₀).map_ne_zero_iff.mpr hv))


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
