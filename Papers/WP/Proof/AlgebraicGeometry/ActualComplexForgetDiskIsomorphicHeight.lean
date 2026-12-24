import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskIsomorphicCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransportWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkIsolatedGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowIsolatedGauge

/-! Vertical curvature on isomorphic centre fibres in two different base charts. -/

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


theorem isomorphic_height {g f : Relative.Field (U)} {g' f' : Relative.Field (W)}
    {a : Relative.Curvature (U)} {a' : Relative.Curvature (W)}
    (h : S.Framed R hx he hY hZ m a) (h' : T.Framed R hx' he hY hZ m a')
    (comp : ∀ i l z w, z ∈ ball (0 : ℂ) (D i).r → w ∈ ball (0 : ℂ) (E l).r →
      (D i).point z = (E l).point w ≫ α.iso.hom →
        g.val i (x, z) = g'.val l (x', w) ∧ f.val i (x, z) = f'.val l (x', w)) :
    (Display.full g a f).potential x = (Display.full g' a' f').potential x' := by
  rw [Display.read,Display.read]
  refine (S.match_slices (M) ((Display.full g a f).slice x) ((Display.full g' a' f').slice x')
    (fun i z => S.family_weight R hx he hY hZ i i z)
    (fun l z => (T.family_weight R hx' he hY hZ l l z).trans
      (T.along_weight α l l z).symm) ?_).equal
  intro i l z hz
  obtain ⟨hd,heq⟩ := S.mixed_expand (M) i l hz
  obtain ⟨ht,hp⟩ := (D i).moves ((M).disk l) hd
  rw [heq] at ht hp
  have he' := hp.trans ((E l).along_point α _)
  obtain ⟨hg,hf⟩ := comp i l z _ hd.1 ht he'
  exact ⟨hg,hf,S.isomorphic_curvature T α R hx hx' he hY hZ m h h' i l z hz⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
