import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceArea

/-! Vertical curvature on a fixed nearby fibre in coordinates from two centres. -/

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
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {l : Fin (n + 1)} {V : Q.Pairs} (m : Hermitian.Metric (line V l))

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

theorem Framed.slice_curvature {A : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (P j).coordinates.domain)
      (_ : Smooth (P.curve j y).prestable.projection)
      (T : System F (P.curve j y)) (A' : Relative.Curvature (T.familyCover R hy he hY hZ)),
      T.Framed R hy he hY hZ m A' →
      ∀ i r (δ : ℂ → ℂ) z, z ∈ closedBall (0 : ℂ) (S.disk i).r →
      δ z ∈ ball (0 : ℂ) (T.disk r).r → AnalyticAt ℂ δ z →
      (∀ᶠ w in 𝓝 z, (H i) (y, w) = (T.disk r).point (δ w) ≫
        pullback.fst pr ((P j).coordinates.point y)) →
      A.vertical y i z = |(fderiv ℝ δ z).det| * A'.vertical y r (δ z) := by
  filter_upwards [ha.slice_germ S R hx he hY hZ m] with y hy'
  intro hy hs' T A' ha' i r δ z hz ht hδ hp
  let D := T.patch r
  let K := D.sheet R hy he hY hZ
  let W := D.familyPoint R hy he hY hZ
  have ht' := ball_subset_closedBall ht
  obtain ⟨hi,ho,hc⟩ := hy' i z hz
  have hu := D.sheet_near R hy he hY hZ ht'
  have hv : Tendsto (fun w => (y, δ w)) (𝓝 z) (𝓝 (y, δ z)) :=
    tendsto_const_nhds.prodMk_nhds hδ.continuousAt.tendsto
  have ht₀ : Tendsto (fun w : ℂ => (y, w)) (𝓝 z) (𝓝 (y, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hi' := ht₀.eventually ho
  have hj := hv.eventually (D.observes_near R hy he hY hZ ht')
  have heq : ∀ᶠ w in 𝓝 z,
      Nonempty (Q.curve (S.patch i).i ((L i) (y, w)) ⟶ Q.curve D.i (K (y, δ w))) := by
    filter_upwards [hi',hj,hp,hδ.continuousAt.eventually (isOpen_ball.eventually_mem ht)]
      with w hw hw' he' hw''
    have he'' : (H i) (y, w) = W (y, δ w) :=
      he'.trans (D.family_at R hy he hY hZ (ball_subset_closedBall hw'')).symm
    rw [he''] at hw
    exact Patch.identified hs' hw hw'
  apply slice_area hδ (A.form i) (A'.form r)
  intro u v
  rw [hc,ha'.reading T R hy he hY hZ m r _ ht']
  exact read_slice_change m hi hu.1 hδ hi'.self_of_nhds.choose hu.2.self_of_nhds.1 heq u v

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
