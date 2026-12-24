import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFewer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickReadingArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickLogBound

/-! Descent of the ordinary density estimate to trinion coordinates. -/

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

theorem trinion_area (p : Surface h₃ C) (hp : ∀ j, p ≠ Surface.marked h₃ j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, ∀ (R : StableMarkedCurveFamily k₀ 0 n)
      [Smooth R.prestable.projection] (D : Disk R.prestable.projection)
      (E : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C),
      (∀ i, ∃ j, E (Surface.marked h j) = Surface.marked h₃ i) →
      ∀ z ∈ ball (0 : ℂ) D.r, (∀ i, D.point z ≠ R.prestable.marks i) →
      E (parametrization h D z) = y →
      Complex.normSq (deriv (flatRead C R E D) z) ≤
        B * Real.exp (hyperbolicLog h V₀ D z) := by
  have ho := (ordinary_iff ((U₃) C).choose (p := (J₃) p)).mpr (by
    intro i
    rw [← develop_mark h₃ (U₃)]
    exact (J₃).injective.ne (hp i))
  have h₀ : p ≠ loc h₃ C true 0 := by rw [loc_infty]; exact hp _
  have hp' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read h₃ C false) p := by
    obtain ⟨u,hu⟩ := (loc_range h₃ C false p).mpr h₀
    rw [hu]
    exact read_analytic _ _ _ _
  let f := read h₃ C false ∘ (J₃).symm
  have hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f ((J₃) p) :=
    hp'.comp_of_eq (((J₃).symm.contMDiff _).of_le (by simp)) ((J₃).symm_apply_apply _)
  obtain ⟨B,hB,hb⟩ := reading_area (Δ₀) f ho hf
  refine ⟨B * 16,by positivity,?_⟩
  filter_upwards [((J₃).contMDiff p).continuousAt.eventually hb] with y hy
  intro R _ D E hm z hz ha he
  let Γ := linearGroup (markedImage (V₀ R).choose)
  let J := develop h V₀ R
  let G := J.symm.trans (E.trans (J₃))
  let g := J ∘ parametrization h D
  have hg : Immerses Γ g z := uniformized_disk h J D hz
  have h₁ : ∀ q, G (oldPoint Γ q) ∈ range (oldPoint (Δ₀)) := by
    intro q
    apply (ordinary_iff ((U₃) C).choose).mpr
    intro i hi
    obtain ⟨j,hj⟩ := hm i
    rw [← develop_mark h₃ (U₃) i,← hj] at hi
    have hq : J.symm (oldPoint Γ q) = Surface.marked h j :=
      E.injective ((J₃).injective hi)
    apply (ordinary_iff (V₀ R).choose (p := oldPoint Γ q)).mp ⟨q,rfl⟩ j
    rw [← develop_mark h V₀ j,← hq]
    exact (J.apply_symm_apply _).symm
  have h₂ (w : ℂ) : (G ∘ g) w = (J₃) (E (parametrization h D w)) := by
    change (J₃) (E (J.symm (J _))) = _
    rw [J.symm_apply_apply]
  have h₃' := hy (G ∘ g) z ((h₂ z).trans (congrArg (J₃) he))
    (map_immerses Γ (Δ₀) G hg)
  have h₄' := map_decreases Γ (Δ₀) G h₁ hg (hyperbolic_ordinary h V₀ D hz ha)
  have hf' : f ∘ G ∘ g = flatRead C R E D := by
    ext1 w
    rw [Function.comp_apply,h₂]
    simp only [f,Function.comp_apply,Diffeomorph.symm_apply_apply,flatRead]
  rw [hf'] at h₃'
  rw [mul_assoc]
  exact h₃'.trans (mul_le_mul_of_nonneg_left h₄' hB)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
