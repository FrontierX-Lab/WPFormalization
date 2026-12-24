import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAvoid

/-! Recentring a moving slice at an ordinary point and transporting its marked upper lift. -/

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
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)


open Moving.FibreIntegral.Relative
variable {S R hx he hY hZ} {y : Model d}
    (h : S.RegularSlice R hx he hY hZ y) (hy : y ∈ (P j).coordinates.domain)
    [Smooth (P.curve j y).prestable.projection] (T : System F (P.curve j y))
    (i : Fin S.size) {z : ℂ}

include h hy in
theorem leaf_centre (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r)
    (ho : ∀ t : Fin n, (H i) (y, z) ≠ (coords).point y ≫ (mark) t) :
    ∃ r, z ∈ (h.sliceChange hy T i r).source ∧
      ∀ t, (T.disk r).point (h.sliceChange hy T i r z) ≠ (P.curve j y).prestable.marks t := by
  have hu := (T.complete_centre R hy he hY hZ).2
    ⟨(h.disk i).point z, h.on_ground i hz⟩ (h.ground i hz).1
  obtain ⟨r, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu.symm ▸ one_ne_zero)
  obtain ⟨w, hw, hw', _⟩ := ((T.regular_centre R hy he hY hZ).disk r).visible_in hn
  have hs : z ∈ (h.sliceChange hy T i r).source := ⟨hz, w, hw, hw'⟩
  refine ⟨r, hs, ?_⟩
  intro t ht
  apply ho t
  rw [(h.transfer hy T i r hs).2, ht]
  exact pullback.lift_fst _ _ _

variable (r : Fin T.size)
local notation "δ" => RegularSlice.sliceChange h hy T i r

theorem leaf_arrow (hz : z ∈ (δ).source)
    (hp : ∀ᶠ w in 𝓝 (y, z), Patch.observes (j := j) F (S.patch i).i ((L i) w) w.1 ((H i) w)) :
    ∀ᶠ w in 𝓝 z,
      Nonempty (Q.curve (S.patch i).i ((L i) (y,w)) ⟶
        Q.curve (T.patch r).i ((T.patch r).a ((δ) w))) := by
  have ht := ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T i r hz).1
  have ha := (h.analytic hy T i r hz).continuousAt
  have hv : Tendsto (fun w => (y, (δ) w)) (𝓝 z) (𝓝 (y, (δ) z)) :=
    tendsto_const_nhds.prodMk_nhds ha.tendsto
  have hi : Tendsto (fun w : ℂ => (y,w)) (𝓝 z) (𝓝 (y, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hi.eventually hp, hv.eventually ((T.patch r).observes_near R hy he hY hZ
    (ball_subset_closedBall ht)), h.transfer_near hy T i r hz,
    ha.eventually (isOpen_ball.eventually_mem ht)] with w hw hw' he' ht'
  change Patch.observes (j := j) F _ _ y ((H i) (y,w)) at hw
  rw [he', ← (T.patch r).family_at R hy he hY hZ (ball_subset_closedBall ht')] at hw
  have hv' := Patch.identified (inferInstance : Smooth (P.curve j y).prestable.projection) hw hw'
  rwa [(T.patch r).sheet_at R hy he hY hZ (ball_subset_closedBall ht')] at hv'
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
