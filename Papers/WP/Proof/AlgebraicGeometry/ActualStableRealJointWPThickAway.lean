import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPairRadius

/-! A local upper estimate from one separated trinion coordinate. -/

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

include s in
theorem separated_bound (p : Surface h₃ C) (hp : ∀ j, p ≠ Surface.marked h₃ j)
    {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 p, ∀ (R : StableMarkedCurveFamily k₀ 0 n)
      [Smooth R.prestable.projection] (D : Patch (forget h) R)
      (J : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C),
      (∀ i, ∃ j, J (Surface.marked h j) = Surface.marked h₃ i) →
      ∀ z ∈ ball (0 : ℂ) D.disk.r, (∀ i, D.disk.point z ≠ R.prestable.marks i) →
      J (parametrization h D.disk z) = y →
      (∀ t ∈ ball (read h₃ C false y) r, ∀ j, (L₀) t ≠ J (Surface.marked h j)) →
      fibreRatio M D V₀ z ≤ b := by
  obtain ⟨K,hK,hk⟩ := pair_bound V₀ C s M
  obtain ⟨B,_,hb⟩ := trinion_area V₀ C p hp
  refine ⟨K * ((2 / r) ^ 2 * B),?_⟩
  filter_upwards [hb] with y hy
  intro R _ D J hm z hz ho he hs
  obtain ⟨a,b,hab,hu⟩ := hk R D hz ho
  obtain ⟨E,ha,hb⟩ := pair_chart C R h hab
  have hsep := pair_radius C R E J hm ha hb D.disk hz ho hr (by rw [flatRead,he]; exact hs)
  have hd := hy R D.disk J hm z hz ho he
  have hd' := hsep.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  have hw := (hu E ha hb).trans (mul_le_mul_of_nonneg_left hd' hK)
  rw [← mul_assoc ((2 / r) ^ 2),← mul_assoc K] at hw
  exact (le_trans (le_of_lt (lt_add_one _)) (Real.add_one_le_exp _)).trans
    ((mul_le_mul_iff_left₀ (Real.exp_pos _)).mp hw)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
