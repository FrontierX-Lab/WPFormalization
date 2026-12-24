import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickDomination

/-! The entropy term is bounded on the entire smooth rational locus. -/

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

def entropy (z : ℂ) := Wₖ z * (|fibreRatio M (S.patch k) V₀ z| *
  Real.exp (hyperbolicLog h V₀ (Dₖ) z))

theorem entropy_nonneg (z : ℂ) : 0 ≤ entropy V₀ M R S k z :=
  mul_nonneg (nonnegative R S k z) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

theorem entropy_measurable : Measurable (entropy V₀ M R S k) := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℂ)
  intro u hu
  apply ContinuousAt.continuousWithinAt
  by_cases h' : u ∈ tsupport (Wₖ)
  · obtain ⟨hv,hp⟩ := cell_point R S k (z := u) ⟨S.weight_inner k h',hu⟩
    have he := (ratio_smooth M (S.patch k) V₀ hv hp).continuousAt.abs
    have he' := (hyperbolic_smooth (S.patch k) V₀ hv hp).continuousAt.rexp
    exact (S.weight_smooth k k).continuous.continuousAt.mul (he.mul he')
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem h'] with w hw
  rw [entropy,image_eq_zero_of_notMem_tsupport hw,zero_mul]

theorem entropy_uniform :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (R : StableMarkedCurveFamily k₀ 0 n)
      [Smooth R.prestable.projection] (S : Forget.Fibre.System (forget h) R),
      (∀ k, Integrable (entropy V₀ M R S k)) ∧
      (∑ k, ∫ z, entropy V₀ M R S k z) ≤ b := by
  obtain ⟨C,hC,⟨s⟩⟩ := trinion_source
  obtain ⟨H,hH,hg⟩ := envelope_pointwise V₀ C s M
  refine ⟨H * (Fintype.card (Labels n) * (8 * π)),by positivity,?_⟩
  intro R _ S
  let u₂ := fun k z => ∑ j, envelope C R S k j z
  have hi k : Integrable (fun z => H * u₂ k z) := (family_int C R S k).const_mul _
  have he k : ∀ᵐ z, entropy V₀ M R S k z ≤ H * u₂ k z := by
    have h₀ : ∀ᵐ z : ℂ, z ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (0 : ℂ))
    filter_upwards [h₀] with z hz
    exact hg R S k z hz
  have hf k : Integrable (entropy V₀ M R S k) := by
    apply (hi k).mono' (entropy_measurable V₀ M R S k).aestronglyMeasurable
    filter_upwards [he k] with z hz
    rwa [Real.norm_of_nonneg (entropy_nonneg V₀ M R S k z)]
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∑ k, ∫ z, H * u₂ k z :=
      Finset.sum_le_sum fun k _ => integral_mono_ae (hf k) (hi k) (he k)
    _ ≤ _ := by
      simp_rw [integral_const_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (family_sum C R S) hH

end Cylinder

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
