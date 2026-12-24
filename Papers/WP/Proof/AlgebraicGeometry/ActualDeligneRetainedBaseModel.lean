import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedBaseColumns
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedTriple

/-! An adapted basis on the stable locus yields an integral model over every extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation
open ArbitraryLogarithmic

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (j : Fin (n + 1))
    (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F j))
    (t : pt D ⟶ pt R)

local notation "G" => cartesianStableFamily F t
local notation "X" => kept F j h
local notation "k" => stableOver j F t h
local notation "Y" => kept G j k

variable {H : StableMarkedCurveFamily (pt R) g n} (e : H ≅ kept F j h)

def liftedIso : cartesianStableFamily H t ≅ Y :=
  changedIso e t

private theorem apply_square {A B C D : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] (f : A →+* B) (g : B →+* C) (v : A →+* D) (w : D →+* C)
    (h : g.comp f = w.comp v) (a : A) : w (v a) = g (f a) :=
  (RingHom.congr_fun h a).symm

private theorem forward_changed {J : StableMarkedCurveFamily (pt R) g n}
    (u : H ≅ J) (a : ringOf H) :
    forward (changedIso u t) (pull H t a) = pull J t (forward u a) :=
  apply_square (forward u) (pull J t) (pull H t) (forward (changedIso u t))
    (pull_forward H t u) a

private theorem change_target {J : StableMarkedCurveFamily (pt R) g n}
    (u : H ≅ J) (a : ringOf H) {B : StableMarkedCurveFamily (pt D) g n}
    (sq : cartesianStableFamily J t = B) (i : cartesianStableFamily H t ≅ B)
    (p : ringOf J →+* ringOf B) (hi : HEq i (changedIso u t)) (hp : HEq p (pull J t)) :
    forward i (pull H t a) = p (forward u a) := by
  subst B
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hp
  exact forward_changed t u a

theorem forward_pull (a : ringOf H) :
    forward (liftedIso j F h t e) (pull H t a) = pullOld j F h t (forward e a) := by
  exact change_target t e a (B := Y) rfl (liftedIso j F h t e) (pullOld j F h t)
    HEq.rfl HEq.rfl

def model {d r : ℕ} {x : SectionBasis H d r} {c : Chart F j} (z : c.Extension h (x.move e)) :
    IntegralFrame H F t j k (liftedIso j F h t e) c x where
  frame := z.frame
  old i := by
    rw [z.old_val,SectionBasis.move_val,forward_pull,raise_pull]
  jet := z.jet_val

def modelTriple {x : Triple H} {c : Chart F j} (z : c.Upgrade h (across x e)) :
    IntegralTriple H F t j k (liftedIso j F h t e) c x where
  two := model j F h t e (x := x.two) z.two
  three := model j F h t e (x := x.three) z.three
  four := model j F h t e (x := x.four) z.four

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
