import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickExpression

/-! Coordinates on a rational curve normalized by a pair of old labels. -/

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


theorem pair_labels (h : 2 < 2 * 0 + n) {a b : Fin n} (hab : a ≠ b) :
    ∃ w : Fin 3 ↪ Fin n, w 0 = a ∧ w 2 = b := by
  obtain ⟨c,hc,hc'⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
    have h₂ : 2 < n := by omega
    by_contra! h'
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a,b} := by
      intro t _
      by_cases ha : t = a
      · simp [ha]
      · simp [h' t ha]
    have ht := Finset.card_le_card hsub
    rw [Finset.card_univ,Fintype.card_fin,Finset.card_pair hab] at ht
    omega
  let w : Fin 3 → Fin n := ![a,c,b]
  have hw : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [w,hab,hab.symm,hc,hc.symm,hc',hc'.symm] at hij ⊢
  exact ⟨⟨w,hw⟩,rfl,rfl⟩

theorem pair_chart (h : 2 < 2 * 0 + n) {a b : Fin n} (hab : a ≠ b) :
    ∃ E : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C,
      E (Surface.marked h a) = loc h₃ C false 0 ∧ E (Surface.marked h b) = loc h₃ C true 0 := by
  obtain ⟨w,ha,hb⟩ := pair_labels h hab
  let _ : Smooth (𝟙 _ ≫ R.prestable.projection) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension R (𝟙 _)
  rw [Category.id_comp] at hd
  let X := actualStableSelectedMarks w R
    (actualSelectedThreeStable (𝟙 k₀) w R
      (actualMarkedIrreducibleFibres_of_smooth (𝟙 k₀) R))
  let T := actualStableTrinion_isTerminal (𝟙 k₀)
  let a' : X ⟶ C := T.from X ≫ Groupoid.inv (T.from C)
  obtain ⟨E,hE⟩ := analytic_trinion h R C a'.iso a'.hom_over
  refine ⟨E,?_,?_⟩
  · rw [← ha,loc_zero]
    exact Surface.ext ((hE _).trans (a'.marks 0))
  · rw [← hb,loc_infty]
    exact Surface.ext ((hE _).trans (a'.marks 2))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
