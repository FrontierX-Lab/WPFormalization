import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchAnchor

/-! Transport the extra mark into the total space of the common target family. -/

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

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Patch

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

def relay : pullback L M ⟶ (A).span.curve :=
  (A).span.leftCart.lift (B ≫ F.position D.i) V (by
    rw [Category.assoc,F.position_base]
    exact pullback.condition)

def place : pullback L M ⟶ (P.family j).family.prestable.curve :=
  D.relay R ≫ (A).span.toRight

theorem relay_left : D.relay R ≫ (A).span.toLeft = B ≫ F.position D.i :=
  (A).span.leftCart.lift_fst _ _ _

theorem relay_base : D.relay R ≫ (A).span.projection = V :=
  (A).span.leftCart.lift_snd _ _ _

theorem place_base :
    D.place R ≫ (P.family j).family.prestable.projection = V ≫ (A).span.right := by
  rw [place,Category.assoc,(A).span.rightCart.w,← Category.assoc,D.relay_base]

theorem place_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) {w : Point (pullback L M)}
    (hl : w ≫ B = (F D.i).point (D.a z)) (hv : w ≫ V = D.anchor R hx) :
    w ≫ D.place R = D.disk.point z ≫ pullback.fst (P.family j).family.prestable.projection
      ((P j).coordinates.point x) := by
  obtain ⟨_,_,a,ha,hi,hj⟩ := D.anchor_spec R hx
  let t := D.disk.point z ≫ D.u.iso.inv
  have ht : t ≫ (P.curve J D.x).prestable.projection = 𝟙 _ := by
    rw [show t = D.disk.point z ≫ D.u.symm.iso.hom from rfl,Category.assoc,D.u.symm.hom_over]
    exact D.disk.ground_eq hz
  have he : w ≫ D.relay R = t ≫ a := by
    apply (A).span.leftCart.hom_ext
    · rw [Category.assoc,D.relay_left,← Category.assoc,hl,Category.assoc,hi]
      have h := F.atPoint_position _ (D.lands z) (D.projects z hz) D.u
      rw [D.position z hz] at h
      exact h.symm.trans (Category.assoc _ _ _).symm
    change t ≫ (P.comparisonOfIso D.valid hx D.u).projection = 𝟙 _ at ht
    rw [Category.assoc,D.relay_base,hv,Category.assoc,ha,← Category.assoc,ht,Category.id_comp]
  rw [place,← Category.assoc,he,Category.assoc,hj]
  change (_ ≫ D.u.iso.inv) ≫ D.u.iso.hom ≫ _ = _
  rw [Category.assoc,Iso.inv_hom_id_assoc]
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
