import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalGenericStable
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneComparisonFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartArbitraryBaseChange

/-! Trace a comparison through the contraction over a stable test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation SepTree.Cutting Clutch.Contract
open ArbitraryLogarithmic
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {S T W : Scheme.{0}} {g n : ℕ} {R : Type} [CommRing R]
    {A : StableMarkedCurveFamily S g (n + 1)} {B : StableMarkedCurveFamily T g n}
    {p : S ⟶ pt ℂ} {q : T ⟶ pt ℂ} (D : Drop A)
    (C : MarkedChartSpan p q D.old B W)
    (w : pt R ⟶ W) (u : pt R ⟶ S) (v : pt R ⟶ T)
    {h : HasFiniteGeometricAutomorphisms (Relative.retained (cartesianStableFamily A u) 0)}
    (e : cartesianStableFamily B v ≅ kept (cartesianStableFamily A u) 0 h)

local notation "P" => A.prestable.projection
local notation "Q" => B.prestable.projection
local notation "f" => pullback.fst P u
local notation "r" => pullback.snd P u
local notation "b" => pullback.fst Q v
def Through : Prop :=
  ∃ z : pullback P u ⟶ C.curve, z ≫ C.projection = r ≫ w ∧ z ≫ C.toLeft = f ≫ D.c ∧
    z ≫ C.toRight = e.inv.iso.hom ≫ b

set_option maxHeartbeats 1300000 in
-- Trace the three arrows through the actual Cartesian comparison scheme.
theorem through_exists (hl : w ≫ C.left = u) (hr : w ≫ C.right = v)
    (hu : Safe (B := A) u) :
    ∃ e : cartesianStableFamily B v ≅
      kept (cartesianStableFamily A u) 0 (retained_stable u hu), Through D C w u v e := by
  subst u v
  let L := C.reindex w
  let c := fibreMap (w ≫ C.left) D.c D.over_base
  let i := L.leftCart.isoPullback
  let j := L.rightCart.isoPullback
  let z := c ≫ i.inv ≫ pullback.fst C.projection w
  refine ⟨(asFamilyIso (forward D (w ≫ C.left) hu) ≪≫ spanIso L).symm,z,?_,?_,?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc i.inv]
    change c ≫ (i.inv ≫ L.projection) ≫ w = _
    rw [L.leftCart.isoPullback_inv_snd,← Category.assoc]
    exact congrArg (· ≫ w) (fibreMap_snd _ D.c D.over_base)
  · rw [Category.assoc,Category.assoc]
    change c ≫ i.inv ≫ L.toLeft = _
    rw [L.leftCart.isoPullback_inv_fst]
    exact fibreMap_fst _ D.c D.over_base
  · rw [Category.assoc, Category.assoc]
    change c ≫ i.inv ≫ L.toRight =
      (c ≫ i.inv ≫ j.hom) ≫ pullback.fst B.prestable.projection L.right
    rw [Category.assoc, Category.assoc,L.rightCart.isoPullback_hom_fst]

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
