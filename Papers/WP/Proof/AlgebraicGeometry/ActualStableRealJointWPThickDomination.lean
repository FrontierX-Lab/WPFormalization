import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickEnvelope

/-! Uniform absolute entropy domination by the finite cylinder family. -/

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


variable (E : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C)
    {a b : Fin n} (ha : E (Surface.marked h a) = loc h₃ C false 0)
    (hb : E (Surface.marked h b) = loc h₃ C true 0)
    (D : Disk R.prestable.projection)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (ho : ∀ j, D.point z ≠ R.prestable.marks j)


namespace Cylinder

variable (S : Forget.Fibre.System (forget h) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
local notation "L" z:max => Diffeomorph.symm E (loc h₃ C false z)


open Moving.FibreIntegral
local notation "G" => flatRead C R E (Dₖ)

include s in
theorem envelope_pointwise :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (R : StableMarkedCurveFamily k₀ 0 n)
      [Smooth R.prestable.projection] (S : Forget.Fibre.System (forget h) R)
      (k : Fin S.size) (z : ℂ), z ≠ 0 →
      S.weight k k z * (|fibreRatio M (S.patch k) V₀ z| *
        Real.exp (hyperbolicLog h V₀ (S.disk k) z)) ≤
      H * ∑ j, envelope C R S k j z := by
  obtain ⟨H,hH,hg⟩ := entropy_pointwise V₀ C s M
  refine ⟨H,hH,?_⟩
  intro R _ S k z hz
  by_cases hw : z ∈ tsupport (S.weight k k)
  · have hu : z ∈ cell R S k := ⟨S.weight_inner k hw,hz⟩
    obtain ⟨ht,ho⟩ := cell_point R S k hu
    obtain ⟨a,b,hab,he⟩ := hg R (S.patch k) ht ho
    let e := pair_chart C R h hab
    obtain ⟨i,hi⟩ := he e.choose e.choose_spec.1 e.choose_spec.2
    let j : Labels n := (⟨(a,b),hab⟩,i)
    refine (mul_le_mul_of_nonneg_left hi (nonnegative R S k z)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun l _ => envelope_nonneg C R S k l z) (Finset.mem_univ j)) hH)
    rw [envelope,panel,indicator_of_mem hu]
    rw [mul_assoc H,mul_left_comm]
  rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]
  exact mul_nonneg hH (Finset.sum_nonneg fun j _ => envelope_nonneg C R S k j z)

end Cylinder

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
