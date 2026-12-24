import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormGlue

/-! Regularity on the full old disk after multiplication by the two marked factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation Surface.Realizable

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "F" => forget hr
local notation "P₀" => domains hr
local notation "Q" => source hr
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "W" => Model (WP.dimension g n)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "o₀" => LocalChart.point (FramedChart.coordinates (P₀ idx))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "p₀" => spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)
local notation "G" j:max => spinImage hr hx S j
local notation "H" j:max => Patch.familyPoint (S.patch j) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "o₁" => LocalChart.point (FramedChart.coordinates (Q i))
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "π₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "j₁" => pullback.fst (π₁) (o₁ x)

variable {J : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ} {w : ℂ}

local notation "Q₀" => spinOldForm hr hx S J c

set_option maxHeartbeats 850000 in
-- Use the two centres of the original fibre system and compute the value at the new point.
theorem spin_old_extension (hk : (S.disk k).point 0 = (Y).prestable.marks 0)
    (t : Fin n) {R : ℝ} {U B : ℂ}
    (hc : ∀ w ∈ ball (0 : ℂ) R, H₀ J c (m₀ x, w) ∧
      ∀ j, j ≠ t → J (m₀ x, w) ≠ o₀ (m₀ x) ≫ mk₀ j)
    (hU : U ∈ ball (0 : ℂ) R) (hB : B ∈ ball (0 : ℂ) R)
    (hu : J (m₀ x, U) = o₀ (m₀ x) ≫ mk₀ t) (hb : J (m₀ x, B) = (p₀) x)
    (v : Model d₄) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball (0 : ℂ) R) ∧
      (∀ w ∈ ball (0 : ℂ) R, w ≠ U → w ≠ B → f w = (w - B) * (w - U) * (Q₀) v w) ∧
      f B = (B - U) * fibre_residue h₀ S k v / deriv (spinOldRead hr hx S k c) 0 := by
  obtain ⟨l,hl,_⟩ := S.centre t.succ
  have he : (G l) (x, 0) = J (m₀ x, U) :=
    (spin_image_mark hr hx S l t.succ hl).trans ((total_succ hr hx t).trans hu.symm)
  have he' : (G k) (x, 0) = J (m₀ x, B) :=
    (spin_image_mark hr hx S k 0 hk).trans ((total_zero hr hx).trans hb.symm)
  have hn : U ≠ B := by
    intro h
    rw [h] at he
    have hm := (spin_old_overlap hr hx S l k (mem_ball_self (S.disk l).small.pos)
      (mem_ball_self (S.disk k).small.pos) (he.trans he'.symm)).2.2
    exact Fin.succ_ne_zero t
      (Orders.marks_injective (C := Y) (hl.symm.trans (hm.trans hk)))
  obtain ⟨a,ha,_,ha'⟩ := spin_form_pole hr hx S l t.succ hl
    (fun w hw => (hc w hw).1) hU he v
  obtain ⟨b,hb₀,hb₁,hb'⟩ := spin_form_pole hr hx S k 0 hk
    (fun w hw => (hc w hw).1) hB he' v
  obtain ⟨f,hf,hg,hf'⟩ := spin_pair_extend hn
    (fun _ hw => spin_old_regular hr hx S t hc hU hB hu hb v hw) ha ha' hb₀ hb'
  exact ⟨f,hf,hg,by rw [hf',hb₁,mul_div_assoc]⟩

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
