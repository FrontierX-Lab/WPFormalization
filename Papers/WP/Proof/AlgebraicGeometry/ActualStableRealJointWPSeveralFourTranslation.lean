import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourShift


/-! Holomorphic centering fixes the residual of a punctured Liouville metric. -/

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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Several

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {qₙ : ℕ}
local notation "h₄" => (Surface.Sphere.Universal.stable_count qₙ)
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedSphereMetric h₄)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 ((qₙ + 3) + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (Surface.Sphere.Universal.stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (Surface.Sphere.Universal.stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (Surface.Sphere.Universal.stable_count qₙ)) ((domains
      (Surface.Sphere.Universal.stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


theorem residual_shift {σ : Model d₄ → ℂ}
    (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) {f g : B → ℝ}
    (hf : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ f p)
    (hg : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ g p)
    (hq : Equation Z₄ (asComplex f) (x, z)) (hr : Equation Z₄ (asComplex g) (x, z))
    (he : f =ᶠ[𝓝 (x, z)] g ∘ (fourth_shift σ ha h₀).F) (u v : Model d₄) :
    residual J₄ f u v (x, z) = residual J₄ g u v (x, z) := by
  obtain ⟨a, ha', ea⟩ := extend_germ hf
  obtain ⟨b, hb', eb⟩ := extend_germ hg
  let T := fourth_shift σ ha h₀
  have hz : z ∈ T.coord.source := Set.mem_univ _
  have ht : Tendsto T.F (𝓝 (x, z)) (𝓝 (x, z)) := by
    have h := (T.smooth z hz).self_of_nhds.continuousAt.tendsto
    rw [T.fibre z hz] at h
    exact h
  have hh : a =ᶠ[𝓝 (x, z)] b ∘ T.F := ea.trans (he.trans (eb.symm.comp_tendsto ht))
  have l {m n : B → ℝ} (hm : ContDiff ℝ ∞ m) (em : m =ᶠ[𝓝 (x, z)] n)
      (hn : Equation Z₄ (asComplex n) (x, z)) :
      2 * π ^ 2 * twoTwo (hessian K m) (hessian K m) (hor u) (hor v) A₄ B₄ (x, z) =
        -4 * Real.exp (m (x, z)) * residual J₄ n u v (x, z) := by
    have h : asComplex m =ᶠ[𝓝 (x, z)] asComplex n := em.fun_comp Complex.ofReal
    have hs : Equation Z₄ (asComplex m) (x, z) :=
      ⟨Eventually.of_forall fun _ => asComplex_smooth hm.contDiffAt,
        Eventually.of_forall fun _ => Complex.conj_ofReal _,
        (mixed_germ h _ _).trans (hn.2.2.trans (h.symm.fun_comp Complex.exp))⟩
    have he' : residual J₄ m u v (x, z) = residual J₄ n u v (x, z) :=
      congrArg Complex.im (geo_germ h Z₄ (basePair J₄ u) (basePair J₄ v)).self_of_nhds
    rw [← he']
    exact coefficient_square J₄ hm _ _ _ hs
  have h₁ := l ha' ea hq
  have h₂ := l hb' eb hr
  have h₃ : a (x, z) = b (x, z) := by
    have h := hh.self_of_nhds
    rw [Function.comp_apply, T.fibre z hz] at h
    exact h
  rw [shifted_square σ ha h₀ ha' hb' hh, h₃] at h₁
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) (h₁.symm.trans h₂)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
