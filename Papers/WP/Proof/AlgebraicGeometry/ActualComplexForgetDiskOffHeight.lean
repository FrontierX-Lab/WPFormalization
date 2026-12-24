import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskPuncturedComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRelativeDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransportWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkIsolatedGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowIsolatedGauge

/-! Compare heights using the two quotient logarithms over corresponding points. -/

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
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection] [Smooth (P.curve j' x').prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density
local notation "U" => System.familyCover S R hx he hY hZ
local notation "W" => System.familyCover T R hx' he hY hZ
local notation "D" i => System.disk S i
local notation "E" i => System.disk T i
local notation "M" => System.along α T
local notation "δ" i:max j:max => Disk.change (Disk.small (D i)) (Disk.small (System.disk (M) j))


variable {B' : Type} [CommRing B'] {p' : pt B' ⟶ (P.family j').base}
    {s' : Model d → Point (pt B')}
    {hs' : ∀ᶠ y in 𝓝 x', s' y ≫ p' = (P j').coordinates.point y}
    {S T R hx hx' p s hs he hY hZ m}
    {H : FrameGauge S R hx p s hs he hY hZ m}
    {H' : FrameGauge T R hx' p' s' hs' he hY hZ m}
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p
local notation "G₁" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j')) p'

theorem follows_off_height {v q : PowerPair G} {v' q' : PowerPair G₁}
    {g f : Relative.Field (U)} {g' f' : Relative.Field (W)} {η φ : ℝ → ℝ}
    {a : Relative.Curvature (U)} {a' : Relative.Curvature (W)}
    (ha : S.Framed R hx he hY hZ m a) (ha' : T.Framed R hx' he hY hZ m a')
    (hg : H.Follows v g η) (hg' : H'.Follows v' g' η)
    (hf : H.Follows q f φ) (hf' : H'.Follows q' f' φ)
    (comp : ∀ i l z w, z ∈ ball (0 : ℂ) (D i).r → w ∈ ball (0 : ℂ) (E l).r →
      z ≠ 0 → w ≠ 0 → (D i).point z = (E l).point w ≫ α.iso.hom →
        H.value v i ((S.patch i).a z) = H'.value v' l ((T.patch l).a w) ∧
        H.value q i ((S.patch i).a z) = H'.value q' l ((T.patch l).a w)) :
    (Display.full g a f).potential x = (Display.full g' a' f').potential x' := by
  have both : ∀ i l z w, z ∈ ball (0 : ℂ) (D i).r → w ∈ ball (0 : ℂ) (E l).r →
      z ≠ 0 → w ≠ 0 → (D i).point z = (E l).point w ≫ α.iso.hom →
        g.val i (x, z) = g'.val l (x', w) ∧ f.val i (x, z) = f'.val l (x', w) := by
    intro i l z w hz hw hn hn' hzw
    have h₁ := ball_subset_closedBall hz
    have h₂ := ball_subset_closedBall hw
    obtain ⟨h₃,h₄⟩ := comp i l z w hz hw hn hn' hzw
    rw [(hg i z h₁).self_of_nhds,(hg' l w h₂).self_of_nhds,
      (hf i z h₁).self_of_nhds,(hf' l w h₂).self_of_nhds]
    simp only [Function.comp_apply, (S.patch i).sheet_at R hx he hY hZ h₁,
      (T.patch l).sheet_at R hx' he hY hZ h₂,h₃,h₄,and_self]
  apply S.isomorphic_height T α R hx hx' he hY hZ m ha ha'
  intro i l z w hz hw hzw
  exact ⟨punctured_comparison α (f := g) (f' := g')
      (fun r t u y a b c d e => (both r t u y a b c d e).1) i l z w hz hw hzw,
    punctured_comparison α (f := f) (f' := f')
      (fun r t u y a b c d e => (both r t u y a b c d e).2) i l z w hz hw hzw⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
