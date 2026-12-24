import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDualComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeCollision

/-! Transport a first-order deformation and detect the constant target on an étale chart. -/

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

theorem rigid (hr : 2 < 2 * g + n) (P : Pieces Y d) (hY : chartAtlas Y) (j : Index Y)
    (C : StableMarkedCurveFamily k g n) (a : D ⟶ (P.family j).base)
    (ha : a ≫ (P.family j).ground = base)
    (u : cartesianStableFamily C base ⟶ cartesianStableFamily (P.family j).family a) :
    a = base ≫ red ≫ a := by
  let A : Family g n := ⟨k,inferInstance,𝟙 _,C⟩
  let B := P.family j
  let K := cartesianStableFamily C base
  let L : MarkedChartSpan A.ground B.ground A.family B.family D := {
    curve := K.prestable.curve
    projection := K.prestable.projection
    left := base
    right := a
    comm := (Category.comp_id _).trans ha.symm
    toLeft := pullback.fst C.prestable.projection base
    toRight := u.iso.hom ≫ pullback.fst B.family.prestable.projection a
    leftCart := IsPullback.of_hasPullback _ _
    rightCart := (FreshMark.ofMarkedIso (F := B.family) (b := a) u).1
    marks := K.prestable.marks
    section_eq := K.prestable.section_eq
    leftMarks := cartesianMarks_fst _ _ _ C.prestable.section_eq
    rightMarks := (FreshMark.ofMarkedIso (F := B.family) (b := a) u).2 }
  obtain ⟨U,⟨b⟩,_,_,_,_⟩ := exists_actualStableFiniteDiagonal
    (cartesianStableFamily A.family (pullback.fst A.ground B.ground))
    (cartesianStableFamily B.family (pullback.snd A.ground B.ground))
    (pullback.fst A.ground B.ground ≫ A.ground) hr
  let R : MarkedChartSpan A.ground B.ground A.family B.family U.left :=
    MarkedChartSpan.represented b
  have hc : R.Universal := MarkedChartSpan.represented_universal b
  obtain ⟨w,hw,_⟩ := hc L
  let _ := P.etale hY A j R hc
  have he : w ≫ R.left = base := hw.1
  have hf : w ≫ R.right = a := hw.2.1
  have h := constant R.left (a := w) (b := 𝟙 _) (he.trans (Category.comp_id _).symm)
  rw [← hf]
  exact (congrArg (· ≫ R.right) h).trans (by simp only [Category.assoc])

theorem source {hr : 2 < 2 * g + n} (Q : Pieces Z e) (hZ : chartAtlas Z)
    {F : StableMarkedCurveFamily k g n} {t : Fin n} (J : Test hr F t)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (a : J.B.source ⟶ Q.curve i z) :
    letI := reduced_piece Q i
    ∃ y : D ⟶ (Q.family i).base, red ≫ y = (Q i).coordinates.point z ∧
      y ≫ (Q.family i).ground = base ∧ ¬ Vertical.Vanishes y ((drop hr (Q.family i)).marks t) ∧
      Nonempty (cartesianStableFamily (drop hr (Q.family i)).old y ⟶
        cartesianStableFamily F base) := by
  let _ := reduced_piece Q i
  obtain ⟨W,L,w,_,_,hw,hw'⟩ := compare (A := J.B.A) hr Q hZ i hz J.B.x J.B.base a
  obtain ⟨v,hv,hv'⟩ := lift L.left J.y w (J.center.trans hw.symm)
  obtain ⟨he,⟨e⟩⟩ := onSpan (A := J.B.A) (B := Q.family i) hr L v t
  rw [hv'] at he e
  refine ⟨v ≫ L.right,by rw [← Category.assoc,hv,hw'],?_,fun h => J.active (he.mpr h),
    ⟨e.symm ≫ J.fixed⟩⟩
  rw [Category.assoc,← L.comm,← Category.assoc,hv',J.scalar]

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
