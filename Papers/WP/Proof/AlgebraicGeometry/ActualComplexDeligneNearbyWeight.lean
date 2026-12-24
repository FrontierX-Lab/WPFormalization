import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbySystem
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskIsolatedWeight

/-! Partition positivity and unit weight persist on nearby fibres. -/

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

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]

include R hx he hY hZ

local notation "U" => familyCover S R hx he hY hZ


open Relative
local notation "T" => motion S R hx he hY hZ
variable (i : Fin S.size)

theorem family_positive :
    ∀ᶠ y in 𝓝 x, ∀ z, 0 ≤ restrict y ((U).weight i i) z := by
  have ht : ∀ z, (x, z) ∈ tsupport ((T).weight i i) →
      ∀ᶠ w in 𝓝 (x, z), 0 ≤ (T).weight i i w := by
    intro z hz
    have hk := (T).within_pad i i hz
    have ha := (T).active i i (show z ∈ S.band i i from
      ⟨hk,(T).margin_of_support i i hz⟩)
    have hn := ((T).total_smooth i hk).self_of_nhds.continuousAt.eventually
      (lt_mem_nhds ((T).total_pos i hk))
    filter_upwards [(T).on_small i i ((T).inner i hz),ha,hn] with p hp hy hu
    rw [hp,Motion.ratio,hy]
    exact div_nonneg (S.disk i).bump.nonneg hu.le
  filter_upwards [Nearby.on_support ((T).compact i i) ht] with y hy z
  by_cases h : restrict y ((T).weight i i) z = 0
  · exact le_of_eq h.symm
  exact hy z (subset_closure h)

theorem family_full {M : Set (Point (P.curve a x).prestable.curve)} (hu : S.Isolates M)
    (hi : (S.disk i).point 0 ∈ M) :
    (U).weight i i =ᶠ[𝓝 (x, (0 : ℂ))] 1 := by
  have hm : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ∀ j, j ≠ i → (T).cutoff i j p = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hv : ¬ S.margin i j 0 := by
      rintro ⟨z,hz,h⟩
      have hx' := ball_subset_closedBall (ball_subset_ball (S.disk j).small_lt.le
        ((S.disk j).half_small hz))
      obtain rfl := hu j z hx' (h ▸ hi)
      exact hj (S.distinct h.symm)
    exact ((T).inactive i j hv).mono fun _ hh _ => hh
  have hk := mem_ball_self (x := (0 : ℂ)) (S.disk i).small.pos
  have hp := ball_subset_closedBall (ball_subset_ball (S.disk i).pad.rIn_lt_rOut.le hk)
  filter_upwards [hm,(T).on_small i i hk,(T).total_nonzero i hp] with p hm' he hn
  change (T).weight i i p = 1
  have hs : (T).total i p = (T).cutoff i i p :=
    Finset.sum_eq_single i (fun j _ hj => hm' j hj) (by simp)
  rw [he, Motion.ratio, ← hs,div_self hn]

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
