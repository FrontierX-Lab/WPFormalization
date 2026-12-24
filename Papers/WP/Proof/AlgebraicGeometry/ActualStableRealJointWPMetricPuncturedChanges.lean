import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricPunctures

/-! The finitely many discarded centres do not affect change of disk systems. -/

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

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    {j' : Index Y} {x' : Model d}
    (S : System F (P.curve j x)) (T : System F (P.curve j' x'))
    (α : P.curve j' x' ⟶ P.curve j x) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (hx' : x' ∈ (P j').coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density
local notation "U" => System.familyCover S R hx he hY hZ
local notation "W" => System.familyCover T R hx' he hY hZ
local notation "D" i => System.disk S i
local notation "E" i => System.disk T i
local notation "M" => System.along α T
local notation "δ" i:max j:max => Disk.change (Disk.small (D i)) (Disk.small (System.disk (M) j))


open StableReal.Joint.Physical.Boundary MeasureTheory

theorem external_compact (A : System F C) (d : Disk C.prestable.projection) (l : Fin A.size) :
    HasCompactSupport (A.externalWeight d l) :=
  d.pad.hasCompactSupport.mul_right

theorem punctured (f : Fin S.size → ℂ → ℝ) (g : Fin T.size → ℂ → ℝ)
    (hf : ∀ i, Integrable (f i)) (hg : ∀ l, Integrable (g l))
    (hs : ∀ i z, f i z ≠ 0 → S.weight i i z ≠ 0)
    (ht : ∀ l z, g l z ≠ 0 → T.weight l l z ≠ 0)
    (hc : ∀ i l z, z ∈ (δ i l).source → z ≠ 0 → (δ i l) z ≠ 0 →
      f i z * (M).externalWeight (D i) l z =
        |(fderiv ℝ (δ i l) z).det| * (g l ((δ i l) z) *
          S.externalWeight ((M).disk l) i ((δ i l) z))) :
    (∑ i, ∫ z, f i z) = ∑ l, ∫ z, g l z := by
  have hs' i z h := S.external_inner i (hs i z h)
  have ht' l z h := (M).external_inner l
    (show (M).weight l l z ≠ 0 by rw [T.along_weight]; exact ht l z h)
  have h i := split_integral (hf i) ((M).externalWeight (D i))
    (fun l => ((M).external_smooth (D i) l).continuous)
    ((M).external_compact (D i)) (fun z hz => (M).external_sum (D i) z (hs' i z hz))
  have h' l := split_integral (hg l) (S.externalWeight ((M).disk l))
    (fun i => (S.external_smooth ((M).disk l) i).continuous)
    (S.external_compact ((M).disk l)) (fun z hz => S.external_sum _ z (ht' l z hz))
  simp_rw [h, h']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  exact punctured_pair (δ i l)
    (fun _ hz => ((D i).small.transfer_analytic ((M).disk l).small hz).differentiableAt)
    (fun z hz => (M).external_in _ _ (hs' i z (left_ne_zero_of_mul hz))
      (right_ne_zero_of_mul hz))
    (fun z hz => S.external_in _ _ (ht' l z (left_ne_zero_of_mul hz))
      (right_ne_zero_of_mul hz))
    (hc i l)
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
