import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickShare

/-! Pull a weighted area bound back through an injective holomorphic disk map. -/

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

theorem plane_bound {f : ℂ → ℂ} {g : ℂ → ℝ} {s : Set ℂ}
    (hs : MeasurableSet s) (hd : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hi : InjOn f s) (hg : Integrable g) (hp : ∀ z, 0 ≤ g z) :
    IntegrableOn (fun z => Complex.normSq (deriv f z) * g (f z)) s ∧
      (∫ z in s, Complex.normSq (deriv f z) * g (f z)) ≤ ∫ w, g w := by
  have hf z (hz : z ∈ s) := ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    (s := s)
  have he : EqOn (fun z => |(fderiv ℝ f z).det| • g (f z))
      (fun z => Complex.normSq (deriv f z) * g (f z)) s := by
    intro z hz
    dsimp only
    rw [(hd z hz).fderiv_restrictScalars ℝ, Plane.determinant]
    rfl
  constructor
  · exact ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf hi g).mp
      hg.integrableOn).congr_fun he hs
  rw [← setIntegral_congr_fun hs he,
    ← integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hi g]
  exact setIntegral_le_integral hg (Eventually.of_forall hp)

def cell := ball (0 : ℂ) (Dₖ).small.r \ {0}

omit [Smooth R.prestable.projection] in
theorem cell_measurable : MeasurableSet (cell R S k) :=
  measurableSet_ball.diff (measurableSet_singleton _)

omit [Smooth R.prestable.projection] in
theorem cell_point {z : ℂ} (h : z ∈ cell R S k) :
    z ∈ ball (0 : ℂ) (Dₖ).r ∧
      ∀ j, (Dₖ).point z ≠ R.prestable.marks j := by
  have hz := ball_subset_ball (Dₖ).small_lt.le h.1
  exact ⟨hz,fun j hj => h.2 ((S.patch k).isolated _ (ball_subset_closedBall hz) j hj)⟩

include ha hb in
theorem cell_chart {z : ℂ} (h' : z ∈ cell R S k) :
    DifferentiableAt ℂ (G) z ∧ (L (G z)).point = (Dₖ).point z := by
  obtain ⟨hz,ho⟩ := cell_point R S k h'
  obtain ⟨_,hd,hg⟩ := flat_ordinary C R E ha hb (Dₖ) hz ho
  refine ⟨hd,?_⟩
  rw [← hg.self_of_nhds,Diffeomorph.symm_apply_apply,param_point h (Dₖ) hz]

include ha hb in
theorem cell_injective : InjOn (G) (cell R S k) := by
  intro z hz w hw he
  exact (Dₖ).inj (ball_subset_closedBall (cell_point R S k hz).1)
    (ball_subset_closedBall (cell_point R S k hw).1)
    (((cell_chart C R E ha hb S k hz).2.symm.trans
      (congrArg (fun t => (L t).point) he)).trans (cell_chart C R E ha hb S k hw).2)

end Cylinder

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
