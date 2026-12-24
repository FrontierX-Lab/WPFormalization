import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceChangeCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSlicePunctured

/-! A uniform comparison of the two sheets before choosing either metric. -/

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

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))


theorem slice_arrows :
    ∀ᶠ y in 𝓝 x, ∀ (h : S.RegularSlice R hx he hY hZ y)
      (hy : y ∈ (P j).coordinates.domain) (_ : Smooth (P.curve j y).prestable.projection)
      (T : System F (P.curve j y)) i r z, z ∈ (h.sliceChange hy T i r).source →
      AnalyticAt ℂ (L i) (y, z) ∧
      (L i) (y, z) ∈ (Q (S.patch i).i).coordinates.domain ∧
      ∀ᶠ w in 𝓝 z, Nonempty (Q.curve (S.patch i).i ((L i) (y, w)) ⟶
        Q.curve (T.patch r).i ((T.patch r).sheet R hy he hY hZ
          (y, h.sliceChange hy T i r w))) := by
  let b (i : Fin S.size) (p : Model d × ℂ) := AnalyticAt ℂ (L i) p ∧
    Patch.observes (j := j) F (S.patch i).i ((L i) p) p.1 ((H i) p)
  have hb (i : Fin S.size) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (S.disk i).r) :
      ∀ᶠ p in 𝓝 (x,z), b i p :=
    ((S.patch i).sheet_near R hx he hY hZ hz).1.eventually_analyticAt.and
      ((S.patch i).observes_near R hx he hY hZ hz)
  filter_upwards [eventually_all.mpr (fun i =>
    compact_germ (isCompact_closedBall _ _) (hb i))] with y hy'
  intro h hy hs' T i r z hz
  let δ := h.sliceChange hy T i r
  have hp := h.transfer_near hy T i r hz
  have hδ := h.analytic hy T i r hz
  have hi := ((h.source hy T i r).mp hz).1
  have ht := ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T i r hz).1
  have ho := hy' i z (ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le hi))
  refine ⟨ho.self_of_nhds.1, ho.self_of_nhds.2.choose, ?_⟩
  let D := T.patch r
  let W := D.familyPoint R hy he hY hZ
  have hv : Tendsto (fun w => (y, δ w)) (𝓝 z) (𝓝 (y, δ z)) :=
    tendsto_const_nhds.prodMk_nhds hδ.continuousAt.tendsto
  have ht₀ : Tendsto (fun w : ℂ => (y, w)) (𝓝 z) (𝓝 (y, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hi' := ht₀.eventually (ho.mono fun _ p => p.2)
  have hj := hv.eventually (D.observes_near R hy he hY hZ (ball_subset_closedBall ht))
  filter_upwards [hi',hj,hp,hδ.continuousAt.eventually (isOpen_ball.eventually_mem ht)]
    with w hw hw' he' hw''
  have he'' : (H i) (y, w) = W (y, δ w) :=
    he'.trans (D.family_at R hy he hY hZ (ball_subset_closedBall hw'')).symm
  rw [he''] at hw
  exact Patch.identified hs' hw hw'

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
