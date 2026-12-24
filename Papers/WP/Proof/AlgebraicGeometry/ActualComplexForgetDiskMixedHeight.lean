import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedMatch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkIsolatedGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowIsolatedGauge

/-! Transfer central potential values between two distinct systems of disks. -/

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
    (S T : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density
local notation "U" => System.familyCover S R hx he hY hZ
local notation "W" => System.familyCover T R hx he hY hZ
local notation "D" i => System.disk S i
local notation "E" i => System.disk T i
local notation "δ" i:max j:max => Disk.change (Disk.small (D i)) (Disk.small (E j))

omit [∀ a, LocallyOfFiniteType (Z a).ground] in
theorem mixed_height
    (g f : Relative.Field (U)) (a : Relative.Curvature (U))
    (g' f' : Relative.Field (W)) (a' : Relative.Curvature (W))
    (comp : ∀ i l z, z ∈ (δ i l).source →
      g.val i (x, z) = g'.val l (x, (δ i l) z) ∧
      f.val i (x, z) = f'.val l (x, (δ i l) z) ∧
      a.vertical x i z = |(fderiv ℝ (δ i l) z).det| * a'.vertical x l ((δ i l) z)) :
    (Display.full g a f).potential x = (Display.full g' a' f').potential x := by
  rw [Display.read,Display.read]
  exact (S.match_slices T ((Display.full g a f).slice x) ((Display.full g' a' f').slice x)
    (fun i z => S.family_weight R hx he hY hZ i i z)
    (fun i z => T.family_weight R hx he hY hZ i i z) comp).equal

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
