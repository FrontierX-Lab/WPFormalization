import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickLogBound

/-! Exponential annuli avoiding a finite collection of marked radii. -/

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

include ha hb in
theorem exp_ordinary {r : ℝ} {x : ℂ} (hx : x ≠ 0)
    (hs : ∀ i, i ≠ a → i ≠ b → r ≤ |Real.log ‖p i‖ - Real.log ‖x‖|)
    (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) (i : Fin n) :
    E.symm (loc h₃ C false (x * Complex.exp w)) ≠ Surface.marked h i := by
  intro he
  have hs' : loc h₃ C false (x * Complex.exp w) = E (Surface.marked h i) :=
    E.symm_apply_eq.mp he
  have ha' : i ≠ a := by
    rintro rfl
    rw [ha] at hs'
    exact (mul_ne_zero hx (Complex.exp_ne_zero _)) (loc_injective h₃ C false hs')
  have hb' : i ≠ b := by
    rintro rfl
    rw [hb] at hs'
    exact loc_ne h₃ C _ hs'
  have hu := hs i ha' hb'
  rw [← hs',read_loc,norm_mul,Complex.norm_exp,Real.log_mul (norm_ne_zero_iff.mpr hx)
    (Real.exp_pos _).ne',Real.log_exp,add_sub_cancel_left] at hu
  exact not_lt.mpr (hu.trans (Complex.abs_re_le_norm w)) (mem_ball_zero_iff.mp hw)

theorem log_germ {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f z) (hn : f z ≠ 0) :
    ∃ t : ℂ → ℂ, DifferentiableAt ℂ t z ∧ t z = 0 ∧
      (∀ᶠ y in 𝓝 z, f y = f z * Complex.exp (t y)) ∧
      Complex.normSq (deriv t z) = Complex.normSq (deriv f z) / Complex.normSq (f z) := by
  let t := fun y => Complex.log (f y / f z)
  have hm : f z / f z ∈ Complex.slitPlane := by rw [div_self hn]; exact Complex.one_mem_slitPlane
  have ht : HasDerivAt t ((deriv f z / f z) / (f z / f z)) z :=
    (hf.hasDerivAt.div_const _).clog hm
  refine ⟨t,ht.differentiableAt,by simp [t],?_,?_⟩
  · filter_upwards [hf.continuousAt.eventually (eventually_ne_nhds hn)] with y hy
    unfold t
    rw [Complex.exp_log (div_ne_zero hy hn),mul_div_cancel₀ _ hn]
  rw [ht.deriv,div_self hn,div_one,map_div₀]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
