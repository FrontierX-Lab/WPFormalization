import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickDisk

/-! A bounded weighted trinion coordinate on every smooth rational fibre. -/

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

theorem trinion_source :
    ∃ C : StableMarkedCurveFamily k₀ 0 3, Smooth C.prestable.projection ∧
      Nonempty (unit k₀ ≅ markedCotangent C 0) := by
  let C := originalRelativeTrinionStableFamily (𝟙 k₀)
  obtain ⟨i,z,_,_⟩ := (domains h₃).covers (atlas h₃) C
  exact ⟨(domains h₃).curve i z,actualStableTrinionFamily_smooth (𝟙 k₀) _,
    ⟨fibreFrame ((domains h₃ i).coordinates.point z) ((domains h₃ i).frames 0)⟩⟩



include s in
theorem trinion_patch :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : StableMarkedCurveFamily k₀ 0 n)
      [Smooth R.prestable.projection] (D : Patch (forget h) R)
      {z : ℂ}, z ∈ ball (0 : ℂ) D.disk.r →
      (∀ j, D.disk.point z ≠ R.prestable.marks j) →
      ∃ (a b : Fin n) (u : R.prestable.curve ≅ C.prestable.curve), a ≠ b ∧
        u.hom ≫ C.prestable.projection = R.prestable.projection ∧
        R.prestable.marks a ≫ u.hom = C.prestable.marks 1 ∧
        R.prestable.marks b ≫ u.hom = C.prestable.marks 2 ∧
        D.disk.point z ≫ u.hom = C.prestable.marks 0 ∧
        ∀ t : ℂ → ℂ, DifferentiableAt ℂ t z → t z = 0 →
          (∀ᶠ y in 𝓝 z, D.disk.point y ≫ u.hom = (loc h₃ C false (t y)).point) →
          Real.exp (fibreRatio M D V₀ z) * Real.exp (hyperbolicLog h V₀ D.disk z) ≤
            K * Complex.normSq (deriv t z) := by
  obtain ⟨K,hK,hg⟩ := trinion_global V₀ C s M
  refine ⟨K,hK,?_⟩
  intro R _ D z hz ho
  have hc := ball_subset_closedBall hz
  let A := Vertical.overPoint (forget h) D.i D.u (D.lands z) (D.projects z hc)
  have ha : A.point = D.disk.point z := D.position z hc
  have _ : IsIso A.contract := A.unchanged (fun j e => ho j (ha.symm.trans e))
  have hs : Smooth A.source.prestable.projection := by
    rw [← A.over_base]
    infer_instance
  obtain ⟨j,y,hy,⟨a⟩,ht⟩ := hg D.i (D.a z) (D.lands z) hs
  let X := (Q₀).curve j y
  let v : X ⟶ A.source := Groupoid.inv a
  let E : retainedCurve h X ⟶ R := ⟨v.iso ≪≫ asIso A.contract,by
    rw [Iso.trans_hom,asIso_hom,Category.assoc,A.over_base]
    exact v.hom_over, fun j => by
    change X.prestable.marks j.succ ≫ v.iso.hom ≫ A.contract = _
    rw [← Category.assoc,v.marks,A.marks]⟩
  have he : X.prestable.marks 0 ≫ E.iso.hom = D.disk.point z := by
    change X.prestable.marks 0 ≫ v.iso.hom ≫ A.contract = _
    rw [← Category.assoc,v.marks]
    exact ha
  exact disk_test V₀ C R X E D.disk hz he ht

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
