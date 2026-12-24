import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneStageSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneStageHom
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIteratedPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskOffHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointLog

/-! Convert a pair of comparisons on the displayed fibres into two on the iterated fibres. -/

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


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic Vertical

open Deligne

theorem transfer_pairs {A B C D : StableMarkedCurveFamily k g n}
    (f : A ≅ B) (f' : C ≅ D) (a : D ⟶ B) (β : C ⟶ A)
    (hβ : β = f'.hom ≫ a ≫ f.inv)
    {R R' : Type} [CommRing R] [CommRing R']
    (U : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (U' : StableMarkedCurveFamily (Spec (CommRingCat.of R')) g n)
    (u : ringOf U →+* ringOf A) (v : ringOf U' →+* ringOf C)
    (r : ringOf U →+* ringOf B) (s : ringOf U' →+* ringOf D)
    (hr : r = (forward f).comp u) (hs : s = (forward f').comp v)
    (p : PowerPair U) (q : PowerPair U') (p' : PowerPair A) (q' : PowerPair C)
    (hp : p'.cubic.val = u p.cubic.val ∧ p'.quad.val = u p.quad.val)
    (hq : q'.cubic.val = v q.cubic.val ∧ q'.quad.val = v q.quad.val)
    (h : r p.cubic.val = forward (asFamilyIso a) (s q.cubic.val) ∧
      r p.quad.val = forward (asFamilyIso a) (s q.quad.val)) :
    p'.cubic.val = forward (asFamilyIso β) q'.cubic.val ∧
      p'.quad.val = forward (asFamilyIso β) q'.quad.val := by
  rw [hp.1,hp.2,hq.1,hq.2]
  have e := iterate_square f f' a β hβ u v r s hr hs
  exact ⟨e _ _ h.1,e _ _ h.2⟩

theorem fibre_pair_eq {R : Type} [CommRing R]
    (U : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (z : k ⟶ Spec (CommRingCat.of R)) (p : PowerPair U) :
    (fibrePair U z p).cubic.val = ArbitraryLogarithmic.pull U z p.cubic.val ∧
    (fibrePair U z p).quad.val = ArbitraryLogarithmic.pull U z p.quad.val := ⟨rfl,rfl⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
