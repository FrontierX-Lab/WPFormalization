import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMixedHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyCurvature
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


theorem vertical_area {J : Model d →L[ℝ] Model d} (K : Relative.Change J x)
    {z : ℂ} (hz : z ∈ K.coord.source) (A B : Form (Model d × ℂ))
    (h : ∀ r s, coefficients A r s (x, z) =
      coefficients B (fderiv ℝ K.F (x, z) r) (fderiv ℝ K.F (x, z) s) (K.F (x, z))) :
    coefficients A (ver _ 1) (ver _ Complex.I) (x,z) =
      |(fderiv ℝ K.coord z).det| *
        coefficients B (ver _ 1) (ver _ Complex.I) (x,K.coord z) := by
  rw [h, K.fibre z hz,K.normal hz,K.normal hz,(K.hol z hz).fderiv_restrictScalars ℝ]
  let L := LinearMap.inr ℝ (Model d) ℂ
  let φ := (B (x,K.coord z)).toAlternatingMap.compLinearMap L
  have hv (u v : ℂ) : φ ![u,v] =
      coefficients B (ver _ u) (ver _ v) (x,K.coord z) := by
    change B _ (L ∘ ![u,v]) = B _ ![ver _ u,ver _ v]
    congr 1
    funext i
    fin_cases i <;> rfl
  simpa only [hv] using Density.area φ (fderiv ℂ K.coord z)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
