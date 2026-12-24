import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBandRegular

/-! A model bidisk produces a uniform punctured disk or annulus on every smooth fibre. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]

open Extension
open ComplexEtale.Sheet
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion
variable {T : Scheme.{0}} {F : StableMarkedCurveFamily T g n} {s : Point T}
local notation "p" => F.prestable.projection
local notation "o" => IsLocalRing.closedPoint ℂ

variable {x : Point F.prestable.curve} (M : ModelAt F x)
local notation "X₀" => M.pair.X
local notation "Y₀" => M.pair.Y
local notation "t₀" => M.pair.parameter
local notation "b₀" => M.j ≫ F.prestable.projection
local notation "A₀" => Point M.W

variable {R} (H : Over R F s) (V : Set (Point M.W)) (b : Bool) (r : ℝ)

def Filled (s : Point T) := ∀ a c : ℂ, ‖a‖ < r * Real.exp 1 → ‖c‖ < r * Real.exp 1 →
    a * c = t₀ s → (t₀ s = 0 → c = 0) →
    ∃ u ∈ V, u ≫ b₀ = s ∧ X₀ u = a ∧ Y₀ u = c

theorem filled (D : Window M V) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in around (M.m ≫ b₀), Filled M V r s := by
  obtain ⟨d,hd,h⟩ := M.pair.image V D.central
  refine ⟨d / Real.exp 1,by positivity,?_⟩
  unfold Filled
  rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne']

variable {V b r}

theorem band_point (D : Window M V) (hb : t₀ s = 0 → b = false)
    (h : Filled M V r s) (w : ℂ) (hw : ‖w‖ < r * Real.exp 1)
    (hw' : ‖t₀ s / w‖ < r * Real.exp 1) (hz : w = 0 → t₀ s = 0) :
    let B := band M H V b r hr
    ∃ u ∈ V, u ≫ M.j = (B.value w).point ≫ H.u ∧
      axis M b u = w ∧ axis M (!b) u = t₀ s / w := by
  intro B
  have he : w * (t₀ s / w) = t₀ s := by
    by_cases hn : w = 0
    · rw [hz hn,zero_div,mul_zero]
    exact mul_div_cancel₀ _ hn
  have hs : ∃ u ∈ V, u ≫ b₀ = s ∧ axis M b u = w ∧ axis M (!b) u = t₀ s / w := by
    cases b
    · exact h _ _ hw hw' he (fun ht => by rw [ht,zero_div])
    obtain ⟨u,hu,hu',ha,hc⟩ := h _ _ hw' hw ((mul_comm _ _).trans he)
      (fun ht => (Bool.noConfusion (hb ht)))
    exact ⟨u,hu,hu',hc,ha⟩
  obtain ⟨u,hu,hu',ha,hc⟩ := hs
  obtain ⟨y,hy⟩ := H.exists_point (hr := hr) (u ≫ M.j) (by rw [Category.assoc,hu'])
  have hv : B.value (axis M b u) = y := (realize M H D hb hu hy.symm).1
  rw [ha] at hv
  exact ⟨u,hu,by rw [hv,hy],ha,hc⟩

theorem band_read (D : Window M V) (hb : t₀ s = 0 → b = false)
    (h : Filled M V r s) (w : ℂ) (hw : ‖w‖ < r * Real.exp 1)
    (hw' : ‖t₀ s / w‖ < r * Real.exp 1) (hz : w = 0 → t₀ s = 0) :
    let B := band M H V b r hr
    disk_read R B w ∧ (w = 0 ↔ ∃ i, B.value w = Surface.marked hr i) := by
  intro B
  obtain ⟨u,hu,he,h₁,h₂⟩ := band_point M H (hr := hr) D hb h w hw hw' hz
  have hs := on_base M H he
  have ha := D.good _ hu
  have hd : disk_read R B (axis M b u) := disk_regular M H D hb hu he
  refine ⟨h₁ ▸ hd,?_⟩
  constructor
  · intro h₀
    have ht := hz h₀
    have hx : X₀ u = 0 := by rw [hb ht] at h₁; exact h₁.trans h₀
    have h' := ha.2.2.2.2.2
    have hm : Sheet.retained F M.j u := by
      have hₛ := H.smooth
      subst s
      exact (h' hₛ ht).2 hx
    obtain ⟨i,hi⟩ := hm
    rw [hs] at hi
    exact ⟨i,H.injective (he.symm.trans (hi.trans (H.mark i).symm))⟩
  rintro ⟨i,hi⟩
  by_contra hn
  have hx : X₀ u ≠ 0 ∨ Y₀ u ≠ 0 := by
    cases b
    · exact Or.inl (h₁.trans_ne hn)
    exact Or.inr (h₁.trans_ne hn)
  refine (ha.2.2.2.2.1 hx).2 ⟨i,?_⟩
  rw [hs,he,hi]
  exact H.mark i

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
