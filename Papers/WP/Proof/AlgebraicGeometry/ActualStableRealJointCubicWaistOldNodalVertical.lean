import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSimple

/-! A first jet over the constant old chart detects the collision, even above a nodal curve. -/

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

open Fibre Tail

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem vertical_landing (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (w : Jet.D ⟶ (F i).chart.W) (hw : Jet.red ≫ w = (F i).point z)
    (he : w ≫ (F i).chart.span.right = Jet.base ≫
      (P (F.onIndex i)).coordinates.point (F.onChart i z)) :
    ∃ v, Jet.point ((F i).regular z hz) v = w ∧ fderiv ℂ (F.onChart i) z v = 0 := by
  obtain ⟨v,rfl⟩ := F.landing_jet hr i hz w hw he
  let B := (P (F.onIndex i)).coordinates
  let q := (F i).chart.span.right ≫ B.projection
  have hp : ∀ᶠ x in 𝓝 z, (F i).point x ≫ q = param (F.onChart i x) := by
    filter_upwards [(Q i).coordinates.isOpen.mem_nhds hz] with x hx
    rw [show q = _ from rfl,← Category.assoc,(F i).right x hx]
    exact B.section_eq _ (F.mapsChart i hx)
  refine ⟨v,rfl,Jet.zero_direction ((F i).regular z hz) v q (F.onChart i) hp
    (F.analytic i z hz).differentiableAt ?_⟩
  rw [show q = _ from rfl,← Category.assoc,he,Category.assoc]
  exact congrArg (Jet.base ≫ ·) (B.section_eq _ (F.mapsChart i hz))

theorem collision_vertical (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    (h : F.density i t z = 0) :
    ∃ v, fderiv ℂ (F.onChart i) z v = 0 ∧ fderiv ℂ (F.density i t) z v ≠ 0 := by
  let C := P.curve (F.onIndex i) (F.onChart i z)
  let B := F.fixed i hz (𝟙 _)
  have hm : B.point = C.prestable.marks t := (B.point_eq_iff t).mpr ((F.zero_iff hr i t hz).mp h)
  obtain ⟨J,-⟩ := Moving.mark_order hr C t
  obtain ⟨a,-,-⟩ := J.B.collision_unique (B' := B) t J.mark hm
  let _ := reduced_piece Q i
  obtain ⟨y,hy,hb,hn,⟨b⟩⟩ := Jet.source Q hZ J i hz a
  let L := (F i).chart.span
  let _ : Etale L.left := (F i).chart.etale
  obtain ⟨w,hw,he⟩ := Jet.lift L.left y ((F i).point z) (hy.trans ((F i).left z hz).symm)
  have hw' : w ≫ L.right = Jet.base ≫ (P (F.onIndex i)).coordinates.point (F.onChart i z) := by
    have hc : cartesianStableFamily (old (stableSystem hr) Q i).family (w ≫ L.left) ⟶
        cartesianStableFamily C Jet.base := by rw [he]; exact b
    have hg : (w ≫ L.right) ≫ (P.family (F i).chart.target).ground = Jet.base := by
      rw [Category.assoc,← L.comm,← Category.assoc,he]
      exact hb
    have hf := Jet.rigid hr P hY (F.onIndex i) C (w ≫ L.right) hg
      (hc.symm ≫ (L.reindex w).onCartesianFamilies)
    rw [← Category.assoc Jet.red,hw,show (F i).point z ≫ L.right = _ from (F i).right z hz] at hf
    exact hf
  obtain ⟨v,rfl,hv⟩ := F.vertical_landing hr i hz w hw hw'
  have hd : (Jet.point ((F i).regular z hz) v).appTop (F.coefficient i t) ≠ 0 := by
    intro hh
    rw [coefficient,Derivative.intrinsic_zero] at hh
    apply hn
    rw [← he]
    exact hh
  refine ⟨v,hv,fun h₀ => ?_⟩
  apply Jet.read_ne _ _ hd
  rw [Jet.point_value]
  exact TrivSqZeroExt.ext h h₀

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
