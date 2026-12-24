import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteMotion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRankRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionTangent

/-! A nonzero first-order displacement at each regular point in the actual atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Fibre Fibre.Position SmoothingDensity

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem regular_position (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n}
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (hs : SmoothAt C.prestable.projection
      ((F.fixed i hz u).point (IsLocalRing.closedPoint ℂ))) :
    ∃ w : Jet.D ⟶ (F i).chart.W, Jet.red ≫ w = (F i).point z ∧
      w ≫ (F i).chart.span.right = Jet.base ≫ (P (F.onIndex i)).coordinates.point
        (F.onChart i z) ∧ w ≫ F.position i ≠ Jet.base ≫ (F i).point z ≫ F.position i := by
  let _ := reduced_piece Q i
  let B := F.fixed i hz u
  obtain ⟨J,hJ,y,hy,h⟩ := Position.test_regular hr B.point B.section_eq hs
  have hu : ∃! a : J.source ⟶ B.source, a.iso.hom ≫ B.contract = J.contract := by
    by_cases h : ∃ t, J.point = C.prestable.marks t
    · obtain ⟨t,ht⟩ := h
      exact J.collision_unique t ht (hJ.symm.trans ht)
    push Not at h
    exact J.free_unique hJ
      (J.unchanged_regular (by rw [hJ]; exact hs) h)
      (B.unchanged_regular hs (hJ ▸ h))
  obtain ⟨a,_,_⟩ := hu
  obtain ⟨W,L,l,_,_,hl,hl'⟩ := Jet.compare (A := J.A) hr Q hZ i hz J.x J.base a
  obtain ⟨v,hv,hv'⟩ := Jet.lift L.left y l (hy.trans hl.symm)
  have hm : MovingMark hr J.A C (v ≫ L.left) := hv'.symm ▸ h
  have H := on_span (A := J.A) (B := Q.family i) hr L v hm
  let R := (F i).chart.span
  have he : Jet.red ≫ v ≫ L.right = (F i).point z ≫ R.left := by
    rw [← Category.assoc,hv,hl']
    exact ((F i).left _ hz).symm
  let _ := (F i).chart.etale
  obtain ⟨w,hw,hw'⟩ := Jet.lift R.left _ _ he
  obtain ⟨h₁,h₂⟩ := F.projected_motion i hY C w (by rw [hw']; exact H)
  rw [← Category.assoc Jet.red,hw,
    show (F i).point z ≫ R.right = _ from (F i).right z hz] at h₁
  rw [← Category.assoc Jet.red,hw] at h₂
  exact ⟨w,hw,h₁,h₂⟩

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
