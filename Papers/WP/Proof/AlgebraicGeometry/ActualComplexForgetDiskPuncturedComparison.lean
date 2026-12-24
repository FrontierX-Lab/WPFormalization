import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskPuncturedValues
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

omit [∀ a, LocallyOfFiniteType (Z a).ground] in
theorem punctured_comparison {f : Relative.Field (U)} {f' : Relative.Field (W)}
    (comp : ∀ i l z w, z ∈ ball (0 : ℂ) (D i).r → w ∈ ball (0 : ℂ) (E l).r →
      z ≠ 0 → w ≠ 0 → (D i).point z = (E l).point w ≫ α.iso.hom →
        f.val i (x, z) = f'.val l (x', w))
    (i : Fin S.size) (l : Fin T.size) (z w : ℂ)
    (hz : z ∈ ball (0 : ℂ) (D i).r) (hw : w ∈ ball (0 : ℂ) (E l).r)
    (heq : (D i).point z = (E l).point w ≫ α.iso.hom) :
    f.val i (x, z) = f'.val l (x', w) := by
  let K := (D i).change ((M).disk l)
  have hp : (D i).point z = ((M).disk l).point w := heq.trans ((E l).along_point α w).symm
  have hk : z ∈ K.source := ⟨hz,w,hw,hp⟩
  have hk' : K z = w := (D i).transfer_eq ((M).disk l) hz hw hp
  rw [← hk']
  apply punctured_values K hk (restrict x (f.val i)) (restrict x' (f'.val l))
  · exact (f.smooth i).continuous.comp (continuous_const.prodMk continuous_id)
  · exact (f'.smooth l).continuous.comp (continuous_const.prodMk continuous_id)
  intro t ht hn hn'
  obtain ⟨hu,hu'⟩ := (D i).moves ((M).disk l) ht
  exact comp i l t (K t) ht.1 hu hn hn' (hu'.trans ((E l).along_point α _))

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
