import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskNearby
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskSupportPair
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchSeparateAt

/-! The weights descend to the points of each sufficiently nearby fibre. -/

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

variable {j : Index Y} {x : Model d} (S : System F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "U" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "D" i => Patch.disk (S.patch i)

local notation "T" => motion S R hx he hY hZ

theorem weight_germ (i l a : Fin S.size) {z t : ℂ}
    (hz : (x, z) ∈ tsupport ((T).weight i i)) (ht : (x, t) ∈ tsupport ((T).weight l l)) :
    ∀ᶠ p in 𝓝 ((x, z), (x, t)), (U i) p.1 = (U l) p.2 →
      (T).weight i a p.1 = (T).weight l a p.2 := by
  have hi := (T).inner i hz
  have hl := (T).inner l ht
  have h₁ := ball_subset_closedBall (ball_subset_ball (D i).small_lt.le hi)
  have h₂ := ball_subset_closedBall (ball_subset_ball (D l).small_lt.le hl)
  by_cases h : (D i).point z = (D l).point t
  · have ha : z ∈ (D i).small.overlap (D l).small := ⟨hi,t,hl,h⟩
    have hf := continuous_fst.tendsto ((x, z), (x, t))
    have hs := continuous_snd.tendsto ((x, z), (x, t))
    filter_upwards [hf.eventually ((T).transport i l a ha),
      hf.eventually ((S.patch i).cross_near (S.patch l) R hx he hY hZ h₁ h₂ h),
      hs.eventually ((S.patch l).recover_near R hx he hY hZ h₂)] with p hp hq hr
    intro heq
    have hm : ((T).shift i l).F p.1 = p.2 := by
      change (S.patch i).cross (S.patch l) R hx he hY hZ p.1 = _
      rw [← hq,Patch.bridge,Function.comp_apply,heq]
      exact hr
    rw [hp,Function.comp_apply,hm]
  filter_upwards [(S.patch i).separate_at R hx he hY hZ (S.patch l) h₁ h₂ h] with p hp
  exact fun heq => (hp heq).elim

theorem nearby_weights :
    ∀ᶠ y in 𝓝 x, ∀ i l a, ∀ z t, (y, z) ∈ tsupport ((T).weight i i) →
      (y, t) ∈ tsupport ((T).weight l l) → (U i) (y, z) = (U l) (y, t) →
        (T).weight i a (y, z) = (T).weight l a (y, t) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun l => eventually_all.mpr fun a => ?_
  exact support_pair ((T).compact i i) ((T).compact l l)
    (fun p => (U i) p.1 = (U l) p.2 → (T).weight i a p.1 = (T).weight l a p.2)
    (fun _ _ => S.weight_germ R hx he hY hZ i l a)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
