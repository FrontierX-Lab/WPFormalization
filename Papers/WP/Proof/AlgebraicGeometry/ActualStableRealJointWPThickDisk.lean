import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSource
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMove

/-! A test on two old labels at any ordinary point of a rational family. -/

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

open Sphere Metric
variable (R : StableMarkedCurveFamily k₀ 0 n)
    [Smooth R.prestable.projection]
    (X : StableMarkedCurveFamily k₀ 0 (n + 1)) [Smooth X.prestable.projection]
    (E : retainedCurve h X ⟶ R)
    (L : AtMark X) (D : Disk R.prestable.projection)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (he : X.prestable.marks 0 ≫ E.iso.hom = D.point z)
local notation "h₀" => hyperbolicLog h V₀ (C := R)

variable {K W : ℝ} (hc : testBound C V₀ X W K)


include hc hz he in
theorem disk_test :
    ∃ (a b : Fin n) (u : R.prestable.curve ≅ C.prestable.curve), a ≠ b ∧
      u.hom ≫ C.prestable.projection = R.prestable.projection ∧
      R.prestable.marks a ≫ u.hom = C.prestable.marks 1 ∧
      R.prestable.marks b ≫ u.hom = C.prestable.marks 2 ∧
      D.point z ≫ u.hom = C.prestable.marks 0 ∧
      ∀ t : ℂ → ℂ, DifferentiableAt ℂ t z → t z = 0 →
        (∀ᶠ y in 𝓝 z, D.point y ≫ u.hom = (loc h₃ C false (t y)).point) →
        W * Real.exp ((h₀) D z) ≤ K * Complex.normSq (deriv t z) := by
  obtain ⟨w,v,hw,hm,hv,hh⟩ := hc
  have he₁ : w 1 ≠ 0 := by rw [← hw]; exact w.injective.ne (by decide)
  have he₂ : w 2 ≠ 0 := by rw [← hw]; exact w.injective.ne (by decide)
  obtain ⟨a,ha⟩ := Fin.exists_succ_eq_of_ne_zero he₁
  obtain ⟨b,hb⟩ := Fin.exists_succ_eq_of_ne_zero he₂
  let u := E.iso.symm ≪≫ v
  have hu : E.iso.hom ≫ u.hom = v.hom := by
    rw [show u = _ ≪≫ _ from rfl,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
  refine ⟨a,b,u,?_,?_,?_,?_,?_,?_⟩
  · intro h'
    have := w.injective ((ha.symm.trans (congrArg Fin.succ h')).trans hb)
    exact (by decide : (1 : Fin 3) ≠ 2) this
  · apply (cancel_epi E.iso.hom).mp
    rw [← Category.assoc,hu,hv]
    exact E.hom_over.symm
  · rw [← E.marks,Category.assoc,hu]
    change X.prestable.marks a.succ ≫ v.hom = _
    rw [ha,hm]
  · rw [← E.marks,Category.assoc,hu]
    change X.prestable.marks b.succ ≫ v.hom = _
    rw [hb,hm]
  · rw [← he,Category.assoc,hu]
    simpa only [hw] using hm 0
  intro t ht ht₀ ht'
  let L := atMarkDisc h X
  obtain ⟨p,hp,hp₀,hp',htp,hl⟩ := transfer_trinion V₀ R X E L D hz he
  have hd : DifferentiableAt ℂ t (p 0) := hp₀.symm ▸ ht
  have h₁ : (t ∘ p) 0 = 0 := by rw [Function.comp_apply,hp₀,ht₀]
  have h₂ := hp.continuousAt.tendsto
  rw [hp₀] at h₂
  have h₃' := hh L (t ∘ p) (hd.comp 0 hp) h₁ (by
    filter_upwards [htp,h₂.eventually ht'] with x hx hx'
    rw [← hu,← Category.assoc,hx,hx',Function.comp_apply])
  rw [hl,deriv_comp 0 hd hp,hp₀,Complex.normSq_mul,← mul_assoc,← mul_assoc] at h₃'
  exact le_of_mul_le_mul_right h₃' (Complex.normSq_pos.mpr hp')

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
