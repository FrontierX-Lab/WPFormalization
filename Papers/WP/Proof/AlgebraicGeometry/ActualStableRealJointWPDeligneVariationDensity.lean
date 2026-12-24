import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneMetricShift

/-! The fibre variation density uses the unaltered upper norms and the two actual curvatures. -/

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
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m m' : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ


open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" => familyCover S R hx he hY hZ
local notation "At" r => Patch.i (D r)

open MeasureTheory StableReal.Joint.Physical.Liouville

def verticalReading (i : Fin S.size) (z : ℂ) := readMetric m (At i) (L i) (x, z)
  (ver (Model d) 1) (ver (Model d) Complex.I)

def variationDensity (i : Fin S.size) (z : ℂ) :=
  (U).weight i i (x, z) * (S.logRatio R hx he hY hZ m m' i z *
    (S.verticalReading R hx he hY hZ m i z + S.verticalReading R hx he hY hZ m' i z))

theorem density_control {A A' : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) (ha' : S.Framed R hx he hY hZ m' A') :
    (∀ i, Integrable (S.variationDensity R hx he hY hZ m m' i)) ∧
      (∑ i, ∫ z, S.variationDensity R hx he hY hZ m m' i z) =
        S.shiftEnergy R hx he hY hZ m m' A A' := by
  obtain ⟨u, hu, _⟩ := S.ratio_field R hx he hY hZ m m' ha ha'
  have hi (i z) (h : (U).weight i i (x, z) ≠ 0) : z ∈ (K i) :=
    ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le
      ((S.motion R hx he hY hZ).inner i (subset_closure
        (show (x, z) ∈ Function.support ((U).weight i i) from h))))
  have heq i z (h : z ∈ (K i)) : S.verticalReading R hx he hY hZ m i z +
      S.verticalReading R hx he hY hZ m' i z = A.vertical x i z + A'.vertical x i z :=
    congrArg₂ (· + ·) (ha.reading S R hx he hY hZ m i z h _ _).symm
      (ha'.reading S R hx he hY hZ m' i z h _ _).symm
  constructor
  · intro i
    let K₀ := fibre (U)
    let p (z : ℂ) := u.val i z * (A.vertical x i z + A'.vertical x i z)
    have hp : Continuous p :=
      (u.smooth i).continuous.mul ((A.continuous x i).add (A'.continuous x i))
    have ht : Integrable (fun z => K₀.weight i i z * p z) :=
      ((K₀.smooth i i).continuous.mul hp).integrable_of_hasCompactSupport (K₀.compact i).mul_right
    apply ht.congr
    filter_upwards with z
    change (U).weight i i (x, z) * p z = _
    unfold variationDensity p
    by_cases h : (U).weight i i (x, z) = 0
    · rw [h, zero_mul, zero_mul]
    rw [hu _ _ (hi i z h), heq _ _ (hi i z h)]
  unfold shiftEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  unfold variationDensity
  by_cases h : (U).weight i i (x, z) = 0
  · rw [h, zero_mul, zero_mul]
  rw [heq _ _ (hi i z h)]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
