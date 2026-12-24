import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeResidue

/-! The quadratic transformation law for the actual cotangent on a smooth fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => markedMetric h₄
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "K₄" => prodJ J₄
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "w₄" => leafWeight N₄ h₀ S k
local notation "Λ" f:max u:max => Liouville.lift Z₄ (basePair J₄ u) (asComplex f)
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "δ" => Relative.Change.coord (T₄)
local notation "φ₁" => leafLog N₄ h₀ S l
local notation "A₄" => area (asComplex φ₄)
local notation "A₁" => area (asComplex φ₁)


theorem spin_quadratic_patch (hz : z ∈ (δ).source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (v : Model d₄) :
    fibre_quadratic h₀ S k v z = fibre_quadratic h₀ S l v ((δ) z) * deriv (δ) z ^ 2 := by
  have hd := spin_patch_density hr hx S k l hz ho 0 1
  have hd' := spin_patch_density hr hx S k l hz ho 0 0
  have hn := (T₄).normal hz 1
  have h₁ : (fderiv ℝ (F₄) (x,z) (0,1)).2 = deriv (δ) z := congrArg Prod.snd hn
  have h₀' : (fderiv ℝ (F₄) (x,z) (0,0)).2 = 0 := congrArg Prod.snd (map_zero _)
  rw [h₁] at hd
  rw [h₀'] at hd'
  have he : A₄ (x,z) = conj (deriv (δ) z) * (deriv (δ) z * A₁ (x,(δ) z)) := by
    linear_combination hd - hd'
  have ht := congrArg (conj : ℂ → ℂ) (spin_patch_tangent hr hx S k l hz ho v)
  rw [map_mul,map_mul,starRingEnd_self_apply] at ht
  have ha := (spin_leaf_regular hr hx S k hz.1 ho).2.density_cc
  have hb := (spin_leaf_regular hr hx S l ((δ).map_source hz).1
    (fibre_on_overlap h₀ S k l hz ho)).2.density_cc
  simp only [fibre_quadratic,map_mul,ha,hb]
  rw [he]
  linear_combination deriv (δ) z * A₁ (x,(δ) z) * ht

theorem spin_quadratic_off (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (v : Model d₄) :
    AnalyticAt ℂ (fibre_quadratic h₀ S k v) z := by
  by_cases hn : z = 0
  · subst z
    apply DifferentiableOn.analyticAt (s := ball (0 : ℂ) (S.disk k).small.r) _
      (isOpen_ball.mem_nhds hz)
    intro w hw
    by_cases h : w = 0
    · subst w
      apply DifferentiableAt.differentiableWithinAt
      have h := (spin_leaf_regular hr hx S k hz ho).2
      let f := asComplex φ₄
      let m := tangent J₄ φ₄ v
      let g := area f * m
      have hm : SmoothAt m (x, 0) := dz_smooth (lift_smooth h.smooth Z₄ (basePair J₄ v)) _
      have hf : SmoothAt (area f) (x, 0) := h.smooth.cexp
      have hg : SmoothAt g (x, 0) := hf.mul hm
      have hq : dz Z₄ g (x, 0) = 0 := by
        have ht : dz Z₄ m (x, 0) + m (x, 0) * dz Z₄ f (x, 0) = 0 :=
          mu_harmonic h (basePair J₄ v)
        rw [dz_mul Z₄ hf hm]
        unfold Liouville.area
        rw [dz_exp _ h.smooth]
        linear_combination Complex.exp (f (x, 0)) * ht
      have hv : dz (Liouville.mirror Z₄) (cc g) (x, 0) = 0 := by
        rw [dz_cc _ hg, show Liouville.mirror (Liouville.mirror Z₄) = Z₄ by
          simp [Liouville.mirror], hq, map_zero]
      have hc : SmoothAt (cc g) (x, 0) := Complex.conjCLE.contDiff.contDiffAt.comp _ hg
      have h₁ : HasFDerivAt (fun w : ℂ => (x, w)) (ContinuousLinearMap.inr ℝ (Model d₄) ℂ) 0 :=
        (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
      have ht := (hc.differentiableAt (by simp)).hasFDerivAt.comp 0 h₁
      apply WP.Analysis.PlanarRegularity.differentiableAt_of_dbar_eq_zero ht.differentiableAt
      unfold WP.Analysis.PlanarRegularity.dbar
      rw [ht.fderiv]
      change rd (ver (Model d₄) 1) (cc g) (x, 0) +
        Complex.I * rd (ver (Model d₄) Complex.I) (cc g) (x, 0) = _
      rw [rd_fibre, rd_fibre, hv, mul_zero, mul_zero, add_zero, add_zero, one_mul,
        ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel]
    exact (fibre_quadratic_diff h₀ S k v hw h).differentiableWithinAt
  exact fibre_quadratic_analytic h₀ S k v hz hn

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
