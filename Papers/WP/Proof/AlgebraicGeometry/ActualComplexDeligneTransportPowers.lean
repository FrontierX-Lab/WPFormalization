import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTransferPairs

/-! Convert a pair of comparisons on the displayed fibres into two on the iterated fibres. -/

noncomputable section
set_option autoImplicit false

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

variable {R : Type} [CommRing R] {U : Scheme.{0}} (C : StableMarkedCurveFamily U g n)
    (p : Spec (CommRingCat.of R) ⟶ U) (z : k ⟶ Spec (CommRingCat.of R))
    {w : k ⟶ U} (h : z ≫ p = w)
    (v : PowerPair (cartesianStableFamily C p))


open Deligne

variable {R' : Type} [CommRing R'] {U' : Scheme.{0}} (C' : StableMarkedCurveFamily U' g n)
    (p' : Spec (CommRingCat.of R') ⟶ U') (z' : k ⟶ Spec (CommRingCat.of R'))
    {w' : k ⟶ U'} (h' : z' ≫ p' = w')
    (v' : PowerPair (cartesianStableFamily C' p'))

local notation "G" => cartesianStableFamily C p
local notation "G'" => cartesianStableFamily C' p'
local notation "J" => cartesianStableFamily G z
local notation "J'" => cartesianStableFamily G' z'
local notation "f" => Tail.stage C p z w h
local notation "f'" => Tail.stage C' p' z' w' h'

theorem transport_powers (a : cartesianStableFamily C' w' ⟶ cartesianStableFamily C w)
    (β : (J') ⟶ (J)) (hβ : β = (f').hom ≫ a ≫ (f).inv)
    (hc : specializeAt C p z h v.cubic.val =
      forward (asFamilyIso a) (specializeAt C' p' z' h' v'.cubic.val))
    (hq : specializeAt C p z h v.quad.val =
      forward (asFamilyIso a) (specializeAt C' p' z' h' v'.quad.val)) :
    (fibrePair G z v).cubic.val = forward (asFamilyIso β) (fibrePair G' z' v').cubic.val ∧
    (fibrePair G z v).quad.val = forward (asFamilyIso β) (fibrePair G' z' v').quad.val := by
  exact transfer_pairs (A := J) (B := cartesianStableFamily C w)
    (C := J') (D := cartesianStableFamily C' w')
    (f) (f') a β hβ (G) (G') (ArbitraryLogarithmic.pull G z) (ArbitraryLogarithmic.pull G' z')
    (specializeAt C p z h) (specializeAt C' p' z' h')
    (specialize_stage_hom C p z h) (specialize_stage_hom C' p' z' h') v v'
    (fibrePair G z v) (fibrePair G' z' v') (fibre_pair_eq G z v) (fibre_pair_eq G' z' v') ⟨hc,hq⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
