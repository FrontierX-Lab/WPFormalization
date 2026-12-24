import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDualAtlas

/-! A transverse tangent to the actual coefficient with zero projected tangent. -/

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

namespace Fibre

open Tail SepTree.Cutting

namespace Jet

open PencilSlice

variable {P : Pieces Y d} {Q : Pieces Z e}

theorem projected (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (h : (F.fixed i hz u).point = C.prestable.marks t) :
    ∃ w : D ⟶ (F i).chart.W, red ≫ w = (F i).point z ∧
      w ≫ (F i).chart.span.right = base ≫ (P (F.onIndex i)).coordinates.point
        (F.onChart i z) ∧ w.appTop (F.coefficient i t) ≠ 0 := by
  obtain ⟨J⟩ := Moving.first_order hr C t
  obtain ⟨a,_,_⟩ := J.B.unique (F.fixed i hz u) (J.mark.trans h.symm)
  let _ := reduced_piece Q i
  obtain ⟨y,hy,hb,hn,⟨b⟩⟩ := source Q hZ J i hz a
  let L := (F i).chart.span
  let _ : Etale L.left := (F i).chart.etale
  obtain ⟨w,hw,hw'⟩ := lift L.left y ((F i).point z) (hy.trans ((F i).left z hz).symm)
  refine ⟨w,hw,?_,?_⟩
  · let A := old (stableSystem hr) Q i
    have hc : cartesianStableFamily A.family (w ≫ L.left) ⟶ cartesianStableFamily C base := by
      rw [hw']
      exact b
    have he : (w ≫ L.right) ≫ (P.family (F i).chart.target).ground = base := by
      rw [Category.assoc,← L.comm,← Category.assoc,hw']
      exact hb
    have hf := rigid hr P hY (F.onIndex i) C (w ≫ L.right) he
      (hc.symm ≫ (L.reindex w).onCartesianFamilies)
    rw [← Category.assoc red,hw] at hf
    rw [show (F i).point z ≫ L.right = _ from (F i).right z hz] at hf
    exact hf
  intro he
  rw [Projection.coefficient,Derivative.intrinsic_zero] at he
  apply hn
  rw [← hw']
  exact he

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
