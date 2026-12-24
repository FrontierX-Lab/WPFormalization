import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricDensity

/-! The norm ratio is a scalar under an isomorphism of the underlying pointed curves. -/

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


theorem isomorphic_ratio (i : Fin S.size) (l : Fin T.size) (z : ℂ)
    (hz : z ∈ (δ i l).source) :
    S.logRatio R hx he hY hZ m m' i z =
      T.logRatio R hx' he hY hZ m m' l ((δ i l) z) := by
  obtain ⟨hd, heq⟩ := S.mixed_expand (M) i l hz
  obtain ⟨ht, hp⟩ := (D i).moves ((M).disk l) hd
  rw [heq] at ht hp
  obtain ⟨a, hi, hj, ha, hg⟩ := (S.patch i).branch_near R hx he hY hZ
    ((M).patch l) V hd
  have hc := (S.patch i).cross_at ((M).patch l) R hx he hY hZ
    (ball_subset_closedBall hd.1) (ball_subset_closedBall ht) hp
  have hh := hg.self_of_nhds
  rw [Function.comp_apply, Function.comp_apply, hc,
    ((M).patch l).sheet_at R hx he hY hZ (ball_subset_closedBall ht)] at hh
  have hi' : a.j = (T.patch l).i := hj
  let y := (S.patch i).sheet R hx he hY hZ (x,z)
  have hh' : a.branch.change y = (T.patch l).a ((δ i l) z) := hh
  unfold logRatio logMetric
  have hv (r : Hermitian.Metric (line V 0)) :
      r.normSq a.i y = Complex.normSq ((line V 0).changeFrame a y) *
        r.normSq a.j (a.branch.change y) := r.compatible a _ ha
  change Real.log (m'.normSq (S.patch i).i y) - Real.log (m.normSq (S.patch i).i y) = _
  rw [(T.patch l).sheet_at R hx' he hY hZ (ball_subset_closedBall ht), ← hi, ← hi',
    ← hh', hv, hv, Real.log_mul
      ((Complex.normSq_pos.mpr ((line V 0).nonzero _ y ha)).ne')
      (m'.positive _ _ (a.branch.target (a.branch.change.map_source ha))).ne',
    Real.log_mul ((Complex.normSq_pos.mpr ((line V 0).nonzero _ y ha)).ne')
      (m.positive _ _ (a.branch.target (a.branch.change.map_source ha))).ne',
    add_sub_add_left_eq_sub]
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
