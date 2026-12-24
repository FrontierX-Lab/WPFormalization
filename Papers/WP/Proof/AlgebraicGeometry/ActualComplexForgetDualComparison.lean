import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTransverseTest
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProjection

/-! Moving vertical tests across the original source and target charts. -/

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

variable {A B : Family g (n + 1)} {W : Scheme.{0}} {hr : 2 < 2 * g + n}

open Vertical

theorem atTest [IsAffine A.base] [IsReduced A.base] [IsAffine B.base] [IsReduced B.base]
    (hr : 2 < 2 * g + n) (a : A ⟶ B) (y : D ⟶ A.base) :
    Nonempty (cartesianStableFamily (drop hr A).old y ⟶
      cartesianStableFamily (drop hr B).old (y ≫ a.baseMap)) := by
  obtain ⟨w,hw,he⟩ := (stableSystem hr).map a
  let u := FreshMark.toMarkedIso (F := (drop hr B).old) (G := (drop hr A).old)
    hw (compatible_marks a _ _ he)
  exact ⟨(cartesianStableFamilyFunctor y).map u ≫
    (cartesianStableFamilyComposition a.baseMap y).hom.app _⟩

def across [IsLocallyNoetherian W]
    (L : MarkedChartSpan A.ground B.ground A.family B.family W) :
    A.pull L.left ⟶ B where
  baseMap := L.right
  totalMap := L.onCartesianFamilies.iso.hom ≫ pullback.fst B.family.prestable.projection _
  ground_eq := L.comm.symm
  square := (FreshMark.ofMarkedIso (F := B.family)
    (b := L.right) L.onCartesianFamilies).1
  marks := (FreshMark.ofMarkedIso (F := B.family)
    (b := L.right) L.onCartesianFamilies).2

theorem onSpan [IsAffine A.base] [IsReduced A.base] [IsAffine B.base] [IsReduced B.base]
    (hr : 2 < 2 * g + n) (L : MarkedChartSpan A.ground B.ground A.family B.family W)
    [IsAffine W] [Etale L.left] (y : D ⟶ W) (t : Fin n) :
    (Vanishes (y ≫ L.left) ((drop hr A).marks t) ↔
      Vanishes (y ≫ L.right) ((drop hr B).marks t)) ∧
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
  exact ⟨(natural hr a t y).symm.trans (natural hr b t y),⟨u.symm ≫ v⟩⟩

theorem compare [IsAffine A.base] (hr : 2 < 2 * g + n) (Q : Pieces Z e)
    (hZ : chartAtlas Z) (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (u : Point A.base) (hu : u ≫ A.ground = 𝟙 _)
    (a : cartesianStableFamily A.family u ⟶ Q.curve i z) :
    ∃ (W : Scheme.{0}) (L : MarkedChartSpan A.ground (Q.family i).ground A.family
      (Q.family i).family W) (w : Point W), IsAffine W ∧ Etale L.left ∧
      w ≫ L.left = u ∧ w ≫ L.right = (Q i).coordinates.point z := by
  let s := A.ground
  let p := (Q.family i).ground
  obtain ⟨U,⟨b⟩,_,_,_,_⟩ := exists_actualStableFiniteDiagonal
    (cartesianStableFamily A.family (pullback.fst s p))
    (cartesianStableFamily (Q.family i).family (pullback.snd s p))
    (pullback.fst s p ≫ s) (by omega)
  let L : MarkedChartSpan s p A.family (Q.family i).family U.left :=
    MarkedChartSpan.represented b
  have hc : L.Universal := MarkedChartSpan.represented_universal b
  obtain ⟨w,hw,_⟩ := hc (ofIso A Q i u hu hz a)
  exact ⟨_,L,w,isAffine_of_isAffineHom U.hom,Q.etale hZ A i L hc,hw.1,hw.2.1⟩

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
