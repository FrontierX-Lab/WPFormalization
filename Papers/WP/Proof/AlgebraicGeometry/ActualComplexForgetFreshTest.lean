import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshCritical
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDualAtlas

/-! A vertical tangent where the fresh cotangent map has a nonzero first jet. -/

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

namespace Moving

open SepTree

theorem fresh_order (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n)
    [Smooth F.prestable.projection] (t : Fin n) :
    ∃ J : Jet.Test hr F t, ¬ Vertical.critical (drop hr J.B.A) J.y := by
  let _ := integral F
  let _ := noetherian F
  let _ := valuation F t
  let _ : Algebra ℂ (R F t) := (Spec.preimage (q F t)).hom.toAlgebra
  let _ := (E F t).prestable.proper
  obtain ⟨L⟩ := Collision.make (R := R F t) (E F t) t (a F t)
    (section_eq F t) (distinct F t) (collision F t)
  let G := Trait.modified (R := R F t) L (collision F t)
  let A : Family g (n + 1) := ⟨V F t,inferInstance,q F t,G⟩
  let _ : IsAffine A.base := inferInstanceAs (IsAffine (V F t))
  let _ : IsReduced A.base := inferInstanceAs (IsReduced (V F t))
  let D := drop hr A
  obtain ⟨b,hb⟩ := Trait.comparison (R := R F t) L (collision F t) hr (q F t) D
  let f : cartesianStableFamily D.old (x F t) ⟶ F :=
    (cartesianStableFamilyFunctor (x F t)).map b ≫
    (stage F (q F t) (x F t) (𝟙 _) (base F t)).hom ≫
    (cartesianStableFamilyIdentity.app F).hom
  let B : Lift hr F := ⟨A,inferInstance,inferInstance,x F t,base F t,f⟩
  obtain ⟨y,hy,he,hn⟩ := Jet.moving F t
  have hact : ¬ Vertical.Vanishes y (D.marks t) := fun h =>
    hn (Vertical.modification (R := R F t) L (collision F t) D b hb y h)
  let j := (cartesianStableFamilyFunctor y).map b ≫
    (stage F (q F t) y Jet.base he).hom
  have hfr : ¬ Vertical.critical D y := fun h => hn (Vertical.fresh_modification
    (R := R F t) L (section_eq F t) (collision F t) D b hb y h)
  refine ⟨⟨B,(B.point_eq_iff t).mpr ?_,y,hy,he,hact,j⟩,hfr⟩
  change x F t ≫ G.prestable.marks 0 ≫ D.c = x F t ≫ D.old.prestable.marks t
  apply (cancel_mono b.iso.hom).mp
  rw [Category.assoc,Category.assoc,hb,Category.assoc (x F t),b.marks,
    show G.prestable.marks 0 = _ from Trait.fresh (R := R F t) L
      (collision F t),L.last]
  exact coincide F t

end Moving

namespace Jet

open PencilSlice Vertical

variable {A B : Family g (n + 1)} {W : Scheme.{0}}

theorem fresh_span [IsAffine A.base] [IsReduced A.base] [IsAffine B.base] [IsReduced B.base]
    (hr : 2 < 2 * g + n) (L : MarkedChartSpan A.ground B.ground A.family B.family W)
    [IsAffine W] [Etale L.left] (y : D ⟶ W) :
    (critical (drop hr A) (y ≫ L.left) ↔
      critical (drop hr B) (y ≫ L.right)) ∧
    Nonempty (cartesianStableFamily (drop hr A).old (y ≫ L.left) ⟶
      cartesianStableFamily (drop hr B).old (y ≫ L.right)) := by
  let _ := actualEtale_isReduced L.left
  let _ := LocallyOfFiniteType.isLocallyNoetherian L.left
  let _ : IsAffine (A.pull L.left).base := inferInstanceAs (IsAffine W)
  let _ : IsReduced (A.pull L.left).base := inferInstanceAs (IsReduced W)
  let a := A.pullMap L.left
  let b := across (A := A) (B := B) L
  obtain ⟨u⟩ := atTest hr a y
  obtain ⟨v⟩ := atTest hr b y
  exact ⟨(fresh_natural hr a y).symm.trans (fresh_natural hr b y),⟨u.symm ≫ v⟩⟩

theorem fresh_source {hr : 2 < 2 * g + n} (Q : Pieces Z e) (hZ : chartAtlas Z)
    {F : StableMarkedCurveFamily k g n} {t : Fin n} (J : Test hr F t)
    (hn : ¬ critical (drop hr J.B.A) J.y)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (a : J.B.source ⟶ Q.curve i z) :
    letI := reduced_piece Q i
    ∃ y : D ⟶ (Q.family i).base, red ≫ y = (Q i).coordinates.point z ∧
      y ≫ (Q.family i).ground = base ∧ ¬ critical (drop hr (Q.family i)) y ∧
      Nonempty (cartesianStableFamily (drop hr (Q.family i)).old y ⟶
        cartesianStableFamily F base) := by
  let _ := reduced_piece Q i
  obtain ⟨W,L,w,_,_,hw,hw'⟩ := compare (A := J.B.A) hr Q hZ i hz J.B.x J.B.base a
  obtain ⟨v,hv,hv'⟩ := lift L.left J.y w (J.center.trans hw.symm)
  obtain ⟨he,⟨e⟩⟩ := fresh_span (A := J.B.A) (B := Q.family i) hr L v
  rw [hv'] at he e
  refine ⟨v ≫ L.right,by rw [← Category.assoc,hv,hw'],?_,fun h => hn (he.mpr h),
    ⟨e.symm ≫ J.fixed⟩⟩
  rw [Category.assoc,← L.comm,← Category.assoc,hv',J.scalar]

variable {P : Pieces Y d} {Q : Pieces Z e}

theorem fresh_projected (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (h : (F.fixed i hz u).point = C.prestable.marks t) :
    letI := reduced_piece Q i
    ∃ w : D ⟶ (F i).chart.W, red ≫ w = (F i).point z ∧
      w ≫ (F i).chart.span.right = base ≫ (P (F.onIndex i)).coordinates.point
        (F.onChart i z) ∧ ¬ critical (drop hr (Q.family i)) (w ≫ (F i).chart.span.left) := by
  obtain ⟨J,hj⟩ := Moving.fresh_order hr C t
  obtain ⟨a,_,_⟩ := J.B.unique (F.fixed i hz u) (J.mark.trans h.symm)
  let _ := reduced_piece Q i
  obtain ⟨y,hy,hb,hn,⟨b⟩⟩ := fresh_source Q hZ J hj i hz a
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
  rw [show w ≫ (F i).chart.span.left = _ from hw']
  exact hn

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
