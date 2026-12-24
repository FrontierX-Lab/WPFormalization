import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickAbsoluteRaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSphereUpper

/-! A uniform bound for the fibre term of the stable rational potential. -/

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
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

open Clutch.Contract Extension

local notation "Pₙ" => domains h
local notation "Fₙ" => forget h
variable (hf : FlatAtSites h (specialSites h) M)

local notation "Iₙ" => Index (families h)
local notation "Rₙ" => RealModel (WP.dimension 0 n)
local notation "cₙ" => complexify (WP.dimension 0 n)
local notation "Uₙ" => Surface.genusZero_uniformizes h
open Cylinder

include hf in
theorem sphere_raw_bounded (i : Iₙ) (p : Rₙ) (hp : p ∈ (charts h).C.chart i) :
    ∃ b : ℝ, ∀ᶠ x in 𝓝 p, ∀ hx : x ∈ smoothOpen h i,
      ∃ S : Forget.Fibre.System (forget h) ((domains h).curve i (cₙ x)),
        ‖∑ k, ∫ z, rawDensity M Uₙ hx S k z‖ ≤ b := by
  obtain ⟨b,hb,h₁⟩ := sphere_active_ratio Uₙ M hf
  obtain ⟨u,_,h₂⟩ := entropy_uniform Uₙ M
  obtain ⟨v,h₃'⟩ := vertical_bound M (flat_nodes h hf) i hp
  refine ⟨b * v + u / π,?_⟩
  filter_upwards [h₃'] with x hx' hx
  let _ := hx.2
  let T := (domains h).curve i (cₙ x)
  obtain ⟨S,hS⟩ := hx' hx
  obtain ⟨he,he'⟩ := h₂ T S
  refine ⟨S,le_trans (absolute_sum _ _ _ b (raw_integrable M Uₙ hx S)
    (vertical_integrable M hx S) he ?_) (add_le_add (mul_le_mul_of_nonneg_left hS hb)
      (div_le_div_of_nonneg_right he' Real.pi_pos.le))⟩
  intro k
  have h₀ : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (0 : ℂ))
  filter_upwards [h₀] with z hz
  by_cases hw : S.weight k k z = 0
  · simp only [rawDensity,verticalMass,entropy,hw,zero_mul,mul_zero,zero_div,
      norm_zero,add_zero,le_refl]
  obtain ⟨ht,ho⟩ := cell_point T S k (z := z) ⟨S.weight_inner k (subset_tsupport _ hw),hz⟩
  unfold rawDensity verticalMass entropy
  apply raw_le (weight_positive S k z) (Real.exp_pos _).le
  intro hn
  exact h₁ (S.patch k) ht ho (vertical_support M hx S k ht hn)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
