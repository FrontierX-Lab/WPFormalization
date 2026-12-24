import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMarkMotion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMarkOrder

/-! Vertical first jets at old markings on arbitrary stable fibres. -/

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

open Fibre Fibre.Position

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem marked_position (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n}
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (t : Fin n) (ht : (F.fixed i hz u).point = C.prestable.marks t) :
    ∃ w : Jet.D ⟶ (F i).chart.W, Jet.red ≫ w = (F i).point z ∧
      w ≫ (F i).chart.span.right = Jet.base ≫ (P (F.onIndex i)).coordinates.point
        (F.onChart i z) ∧ w ≫ F.position i ≠ Jet.base ≫ (F i).point z ≫ F.position i := by
  let _ := reduced_piece Q i
  let B := F.fixed i hz u
  obtain ⟨J, hJ, y, hy, h⟩ := Moving.mark_motion hr C t
  obtain ⟨a, _, _⟩ := J.collision_unique (B' := B) t hJ ht
  obtain ⟨W, L, l, _, _, hl, hl'⟩ := Jet.compare (A := J.A) hr Q hZ i hz J.x J.base a
  obtain ⟨v, hv, hv'⟩ := Jet.lift L.left y l (hy.trans hl.symm)
  have hm : MovingMark hr J.A C (v ≫ L.left) := hv'.symm ▸ h
  have H := on_span (A := J.A) (B := Q.family i) hr L v hm
  let R := (F i).chart.span
  have he : Jet.red ≫ v ≫ L.right = (F i).point z ≫ R.left := by
    rw [← Category.assoc, hv, hl']
    exact ((F i).left _ hz).symm
  let _ := (F i).chart.etale
  obtain ⟨w, hw, hw'⟩ := Jet.lift R.left _ _ he
  obtain ⟨h₁, h₂⟩ := F.projected_motion i hY C w (by rw [hw']; exact H)
  rw [← Category.assoc Jet.red, hw,
    show (F i).point z ≫ R.right = _ from (F i).right z hz] at h₁
  rw [← Category.assoc Jet.red, hw] at h₂
  exact ⟨w, hw, h₁, h₂⟩

end Projection

namespace Fibre

namespace Jet

open Tail SepTree.Cutting PencilSlice Vertical

variable {P : Pieces Y d} {Q : Pieces Z e}

theorem marked_fresh (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    {C : StableMarkedCurveFamily k g n}
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (h : (F.fixed i hz u).point = C.prestable.marks t) :
    letI := reduced_piece Q i
    ∃ w : D ⟶ (F i).chart.W, red ≫ w = (F i).point z ∧
      w ≫ (F i).chart.span.right = base ≫ (P (F.onIndex i)).coordinates.point
        (F.onChart i z) ∧ ¬ critical (drop hr (Q.family i)) (w ≫ (F i).chart.span.left) := by
  obtain ⟨J, hj⟩ := Moving.mark_order hr C t
  obtain ⟨a, _, _⟩ := J.B.collision_unique (B' := F.fixed i hz u) t J.mark h
  let _ := reduced_piece Q i
  obtain ⟨y, hy, hb, hn, ⟨b⟩⟩ := fresh_source Q hZ J hj i hz a
  let L := (F i).chart.span
  let _ : Etale L.left := (F i).chart.etale
  obtain ⟨w, hw, hw'⟩ := lift L.left y ((F i).point z) (hy.trans ((F i).left z hz).symm)
  refine ⟨w, hw, ?_, ?_⟩
  · let A := old (stableSystem hr) Q i
    have hc : cartesianStableFamily A.family (w ≫ L.left) ⟶ cartesianStableFamily C base := by
      rw [hw']
      exact b
    have he : (w ≫ L.right) ≫ (P.family (F i).chart.target).ground = base := by
      rw [Category.assoc, ← L.comm, ← Category.assoc, hw']
      exact hb
    have hf := rigid hr P hY (F.onIndex i) C (w ≫ L.right) he
      (hc.symm ≫ (L.reindex w).onCartesianFamilies)
    rw [← Category.assoc red, hw] at hf
    rw [show (F i).point z ≫ L.right = _ from (F i).right z hz] at hf
    exact hf
  rw [show w ≫ (F i).chart.span.left = _ from hw']
  exact hn

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
