import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickCylinder
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickEntropy

/-! A finite set of integrable majorants controls the entropy for every rational fibre. -/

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


local notation "F" => flatRead C R E D
local notation "p" i:max => read h₃ C false (E (Surface.marked h i))

open Cylinder

include s in
theorem entropy_pointwise :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (R : StableMarkedCurveFamily k₀ 0 n)
      [Smooth R.prestable.projection] (D : Patch (forget h) R)
      {z : ℂ}, z ∈ ball (0 : ℂ) D.disk.r →
      (∀ j, D.disk.point z ≠ R.prestable.marks j) →
      ∃ a b : Fin n, a ≠ b ∧
        ∀ E : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C,
          E (Surface.marked h a) = loc h₃ C false 0 →
          E (Surface.marked h b) = loc h₃ C true 0 →
          ∃ i : Fin n, |fibreRatio M D V₀ z| * Real.exp (hyperbolicLog h V₀ D.disk z) ≤
            H * Complex.normSq (deriv (flatRead C R E D.disk) z) *
              Cylinder.kernel (Real.log ‖read h₃ C false (E (Surface.marked h i))‖)
                (flatRead C R E D.disk z) := by
  obtain ⟨K,hK,hg⟩ := pair_bound V₀ C s M
  obtain ⟨B,hB,hb⟩ := ratio_lower M V₀
  refine ⟨cost B K,cost_nonneg hB hK,?_⟩
  intro R _ D z hz ho
  obtain ⟨a,b,hab,he⟩ := hg R D hz ho
  refine ⟨a,b,hab,?_⟩
  intro E ha h₂
  let y := flatRead C R E D.disk z
  let t i := Real.log ‖read h₃ C false (E (Surface.marked h i))‖
  let r i := |t i - Real.log ‖y‖|
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ r ⟨a,Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  unfold Cylinder.kernel
  rw [abs_sub_comm]
  apply entropy_bound hB (Complex.normSq_nonneg _) (Real.exp_pos _).le (hb D hz ho)
    (abs_nonneg _) (he E ha h₂)
  intro hr
  exact cylinder_bound V₀ C R E ha h₂ D.disk hz ho hr (fun j _ _ => hi j (Finset.mem_univ _))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
