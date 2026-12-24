import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcSource
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSupportedComparisons

/-! A formal target line factors to first order through the chosen projection and a stabilizer. -/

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

namespace Arc

open PencilSlice

variable {P : Pieces Y d} {Q : Pieces Z e}

theorem comparison (U : P.Pairs) (i : Index Y)
    (a b : Jet.D ⟶ (P.family i).base)
    (h : a ≫ (P.family i).ground = b ≫ (P.family i).ground)
    (e : cartesianStableFamily (P.family i).family a ⟶
      cartesianStableFamily (P.family i).family b) :
    ∃ w : Jet.D ⟶ (U i i).W, w ≫ (U i i).span.left = a ∧ w ≫ (U i i).span.right = b := by
  let G := (P.family i).family
  let L := cartesianStableFamily G a
  let C : P.Span i i Jet.D := {
    curve := L.prestable.curve
    projection := L.prestable.projection
    left := a
    right := b
    comm := h
    toLeft := pullback.fst G.prestable.projection a
    toRight := e.iso.hom ≫ pullback.fst G.prestable.projection b
    leftCart := IsPullback.of_hasPullback _ _
    rightCart := (FreshMark.ofMarkedIso (F := G) (b := b) e).1
    marks := L.prestable.marks
    section_eq := L.prestable.section_eq
    leftMarks := cartesianMarks_fst _ _ _ G.prestable.section_eq
    rightMarks := (FreshMark.ofMarkedIso (F := G) (b := b) e).2 }
  obtain ⟨w,hw,_⟩ := (U i i).universal C
  exact ⟨w,hw.1,hw.2.1⟩

theorem projected (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (hZ : chartAtlas Z) (U : P.Pairs)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (t : Fin n) (h : Projection.collides (stableSystem hr) Q i t z) (v : Model d) :
    let j := F.onIndex i
    let C := (F i).chart.span
    let L := (U j j).span
    let B := (P j).coordinates
    ∃ (y : Jet.D ⟶ (F i).chart.W) (w : Jet.D ⟶ (U j j).W),
      Jet.red ≫ y = (F i).point z ∧ (y ≫ C.left) ≫ (Q.family i).ground = Jet.base ∧
      y ≫ C.right = w ≫ L.left ∧ (Jet.red ≫ w) ≫ L.right = B.point (F.onChart i z) ∧
      w ≫ L.right ≫ B.projection = step ≫ line (F.onChart i z) v ∧
      (w ≫ L.left) ≫ (P.family j).ground = Jet.base := by
  let j := F.onIndex i
  let C := (F i).chart.span
  let L := (U j j).span
  let B := (P j).coordinates
  obtain ⟨p,hp,hb,hv⟩ := chart B _ v (F.mapsChart i hz)
  obtain ⟨a,ha,hb',⟨u⟩⟩ := source hr F hZ i hz t h p hp
  let _ : Etale C.left := (F i).chart.etale
  obtain ⟨y,hy,he⟩ := Jet.lift C.left a ((F i).point z) (ha.trans ((F i).left z hz).symm)
  have hu : cartesianStableFamily (old (stableSystem hr) Q i).family (y ≫ C.left) ⟶
      cartesianStableFamily (P.family j).family (step ≫ p) := by rw [he]; exact u
  have hl : (y ≫ C.right) ≫ (P.family j).ground = Jet.base := by
    have e : C.left ≫ (Q.family i).ground = C.right ≫ (P.family j).ground := C.comm
    rw [Category.assoc,← e,← Category.assoc,he,hb']
  have hr' : (step ≫ p) ≫ (P.family j).ground = Jet.base := by
    rw [Category.assoc,show p ≫ (P.family j).ground = pi from hb,base]
  obtain ⟨w,hw,hw'⟩ := comparison U j _ _ (hl.trans hr'.symm)
    ((C.reindex y).onCartesianFamilies.symm ≫ hu)
  refine ⟨y,w,hy,?_,hw.symm,?_,?_,?_⟩
  · rw [show y ≫ (F i).chart.span.left = a from he,hb']
  · rw [Category.assoc,hw',← Category.assoc,red,hp]
  · rw [← Category.assoc,hw',Category.assoc,hv]
  rw [hw,hl]

end Arc

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
