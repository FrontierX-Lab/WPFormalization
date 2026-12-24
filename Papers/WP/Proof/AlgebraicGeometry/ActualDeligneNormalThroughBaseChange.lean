import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalThrough

/-! The inverse comparison on the stable curve respects arbitrary base changes. -/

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

variable {K : Type} [CommRing K] (t : pt K ⟶ pt R)
    {h' : HasFiniteGeometricAutomorphisms (Relative.retained (cartesianStableFamily A (t ≫ u)) 0)}
    (d : cartesianStableFamily B (t ≫ v) ≅ kept (cartesianStableFamily A (t ≫ u)) 0 h')

local notation "G" => cartesianStableFamily A u
local notation "H" => cartesianStableFamily B v
local notation "i" => iteratedPullbackIso P u t
local notation "j" => iteratedPullbackIso Q v t
set_option maxHeartbeats 1300000 in
-- Keep the two projections of the iterated fibre as distinct morphisms.
theorem through_square (he : Through D C w u v e)
    (hd : Through D C (t ≫ w) (t ≫ u) (t ≫ v) d) :
    d ≪≫ oldIso 0 h' (stableOver 0 G t h) (direct A u t) =
      direct B v t ≪≫ liftedIso 0 G h t e := by
  obtain ⟨z,hz,hl,hr⟩ := he
  obtain ⟨z',hz',hl',hr'⟩ := hd
  have hi : (i).hom ≫ z' = pullback.fst r t ≫ z := by
    apply C.leftCart.hom_ext
    · rw [Category.assoc,hl',← Category.assoc,iteratedPullbackIso_fst,
        Category.assoc,Category.assoc,hl]
    rw [Category.assoc,hz',← Category.assoc,iteratedPullbackIso_snd,
      Category.assoc,hz,pullback.condition_assoc]
  apply Iso.ext_inv
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · let a := (changedIso e t).inv
    change ((i).hom ≫ d.inv.iso.hom) ≫ pullback.fst Q (t ≫ v) =
      (a.iso.hom ≫ (j).hom) ≫ pullback.fst Q (t ≫ v)
    have ha := e.inv.cartesian_hom_fst t (kept G 0 h).prestable.section_eq
      (H).prestable.section_eq
    change a.iso.hom ≫ pullback.fst (pullback.snd Q v) t =
      pullback.fst r t ≫ e.inv.iso.hom at ha
    rw [Category.assoc,← hr',← Category.assoc,hi,Category.assoc,hr,
      Category.assoc a.iso.hom,iteratedPullbackIso_fst,← Category.assoc a.iso.hom,
      ha,Category.assoc]
  · exact ((d ≪≫ oldIso 0 h' (stableOver 0 G t h) (direct A u t)).inv.hom_over).trans
      (direct B v t ≪≫ liftedIso 0 G h t e).inv.hom_over.symm

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
