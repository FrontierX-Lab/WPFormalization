import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCrossMotion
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


theorem mixed_curvature {a : Relative.Curvature (U)} {a' : Relative.Curvature (W)}
    (h : S.Framed R hx he hY hZ m a) (h' : T.Framed R hx he hY hZ m a')
    (i : Fin S.size) (l : Fin T.size) (z : ℂ) (hz : z ∈ (δ i l).source) :
    a.vertical x i z = |(fderiv ℝ (δ i l) z).det| * a'.vertical x l ((δ i l) z) := by
  let K₀ := S.mixed_change T R hx he hY hZ i l
  apply vertical_area K₀ hz (a.form i) (a'.form l)
  intro u v
  obtain ⟨hd,heq⟩ := S.mixed_expand T i l hz
  obtain ⟨ht,_⟩ := (D i).moves (E l) hd
  rw [h.reading _ _ _ _ _ _ _ _ _ (ball_subset_closedBall hd.1)]
  refine ((S.patch i).match_metric R hx he hY hZ (T.patch l) m hd u v).trans ?_
  have aux (u v : Model d × ℂ) :
      coefficients (a'.form l) u v (K₀.F (x,z)) =
        readMetric m (T.patch l).i ((T.patch l).sheet R hx he hY hZ) (K₀.F (x,z)) u v := by
    rw [K₀.fibre z hz]
    rw [heq] at ht
    exact h'.reading _ _ _ _ _ _ _ _ _ (ball_subset_closedBall ht) u v
  exact (aux _ _).symm

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
