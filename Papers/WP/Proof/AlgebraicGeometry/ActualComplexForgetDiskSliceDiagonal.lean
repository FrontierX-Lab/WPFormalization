import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskSupportSlice

/-! Transport each nonzero weight to a diagonal weight on the same moving point. -/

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

theorem slice_inner :
    ∀ᶠ y in 𝓝 x, ∀ i z, (y, z) ∈ tsupport ((T).weight i i) →
      z ∈ ball (0 : ℂ) (D i).small.r := by
  refine eventually_all.mpr fun i => support_slice ((T).compact i i)
    (fun q => q.2 ∈ ball (0 : ℂ) (D i).small.r) ?_
  intro z hz
  exact (continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem ((T).inner i hz))

theorem slice_diagonal :
    ∀ᶠ y in 𝓝 x, ∀ i l z, (y, z) ∈ tsupport ((T).weight i i) →
      (y, z) ∈ tsupport ((T).weight i l) →
      ∃ t, (U l) (y, t) = (U i) (y, z) ∧ (T).weight l l (y, t) = (T).weight i l (y, z) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun l =>
    support_intersection ((T).compact i i) (isClosed_tsupport ((T).weight i l))
      (fun q => ∃ t, (U l) (q.1, t) = (U i) q ∧ (T).weight l l (q.1, t) = (T).weight i l q) ?_
  intro z hz ht
  have ho := (T).inside i l hz ht
  filter_upwards [S.family_position R hx he hY hZ i l ho,(T).transport i l l ho] with p hp hp'
  exact ⟨((T).shift i l).F p |>.2,hp,hp'.symm⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
