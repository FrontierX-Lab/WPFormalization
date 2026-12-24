import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricRatioChange

/-! Exact chart changes for all smooth regularizations with both partitions in place. -/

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
    [Smooth (P.curve j x).prestable.projection]
    [Smooth (P.curve j' x').prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m m' : Hermitian.Metric (line V 0))


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density
local notation "U" => System.familyCover S R hx he hY hZ
local notation "W" => System.familyCover T R hx' he hY hZ
local notation "D" i => System.disk S i
local notation "E" i => System.disk T i
local notation "M" => System.along α T
local notation "δ" i:max j:max => Disk.change (Disk.small (D i)) (Disk.small (System.disk (M) j))


theorem isomorphic_reading (i : Fin S.size) (l : Fin T.size) (z : ℂ)
    (hz : z ∈ (δ i l).source) :
    S.verticalReading R hx he hY hZ m i z =
      |(fderiv ℝ (δ i l) z).det| * T.verticalReading R hx' he hY hZ m l ((δ i l) z) := by
  obtain ⟨a, ha⟩ := S.nearby_curvature R hx he hY hZ m
  obtain ⟨b, hb⟩ := T.nearby_curvature R hx' he hY hZ m
  have hc := S.isomorphic_curvature T α R hx hx' he hY hZ m ha hb i l z hz
  obtain ⟨hd, heq⟩ := S.mixed_expand (M) i l hz
  obtain ⟨ht, _⟩ := (D i).moves ((M).disk l) hd
  rw [heq] at ht
  have h := ha.reading S R hx he hY hZ m i z (ball_subset_closedBall hd.1)
  have h' := hb.reading T R hx' he hY hZ m l ((δ i l) z) (ball_subset_closedBall ht)
  refine Eq.trans (h _ _).symm ?_
  exact hc.trans (congrArg (_ * ·) (h' _ _))

theorem isomorphic_variation (i : Fin S.size) (l : Fin T.size) (z : ℂ)
    (hz : z ∈ (δ i l).source) :
    S.variationDensity R hx he hY hZ m m' i z * (M).externalWeight (D i) l z =
      |(fderiv ℝ (δ i l) z).det| * (T.variationDensity R hx' he hY hZ m m' l ((δ i l) z) *
        S.externalWeight ((M).disk l) i ((δ i l) z)) := by
  have h := S.external_change (M) i l hz
  have hl : (M).externalWeight (D i) l z = T.weight l l ((δ i l) z) :=
    h.1.trans (T.along_weight α l l _)
  have hr : S.weight i i z = S.externalWeight ((M).disk l) i ((δ i l) z) := h.2
  rw [variationDensity, variationDensity, S.family_weight R hx he hY hZ,
    T.family_weight R hx' he hY hZ, hl, hr,
    S.isomorphic_ratio T α R hx hx' he hY hZ m m' i l z hz,
    S.isomorphic_reading T α R hx hx' he hY hZ m i l z hz,
    S.isomorphic_reading T α R hx hx' he hY hZ m' i l z hz]
  ring
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
