import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRatioRead
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePlaceRead

/-! The four lifted coefficients at a nearby matched label give its exact relative evaluation. -/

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
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ

namespace FrameGauge

variable {S R hx p s hs he hY hZ m}
    (H : FrameGauge S R hx p s hs he hY hZ m)
    {z : ℂ}

local notation "u" => Deligne.Split.Vanishing.reading


variable [IsOpenImmersion p]
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ


local notation "C₀" => Pieces.curve P j x
local notation "B₀" i => Patch.familyPoint (D i) R hx he hY hZ
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

def sectionRatio (q : PowerPair G) (r : Fin S.size) (w : Model d × ℂ) :=
  H.coefficient q.cubic r w / H.coefficient q.quad r w

def Presents {a b : ℕ} {y : Model d} (h : s y ≫ p = (P j).coordinates.point y)
    (q : PowerPair G) {X₀ : Triple (P.curve j y)} (C : Data X₀ a b) : Prop :=
  specializeAt base p (s y) h q.cubic.val = C.cubic.eqn ∧
  specializeAt base p (s y) h q.quad.val = C.quad.eqn

theorem near_ratio (r : Fin S.size) :
    ∀ᶠ w in 𝓝 (x, (0 : ℂ)), ∀ (h : s w.1 ≫ p = (P j).coordinates.point w.1)
      {a b : ℕ} {A : Cut (P.curve j w.1) a b} {i : Fin b} (Z₀ : Evaluation.Place A i),
      Z₀.point ≫ pullback.fst pr ((P j).coordinates.point w.1) = (B₀ r) w →
      ∀ {a' b' : ℕ} {X₀ : Triple (P.curve j w.1)} (C E : Data X₀ a' b')
        (q q' : PowerPair G), Presents h q C → Presents h q' E →
        H.sectionRatio q r w / H.sectionRatio q' r w = relative C E A i := by
  filter_upwards [H.near_place_read r] with w hw h a b A i Z₀ hz a' b' X₀ C E q q' hc hd
  obtain ⟨l,c,hL,hn,hc'⟩ := hw h Z₀ hz
  exact Z₀.ratio_read hL hr hn C E
    (hc' q.cubic C.cubic hc.1) (hc' q.quad C.quad hc.2)
    (hc' q'.cubic E.cubic hd.1) (hc' q'.quad E.quad hd.2)

theorem near_nonzero (r : Fin S.size) :
    ∀ᶠ w in 𝓝 (x, (0 : ℂ)), ∀ (h : s w.1 ≫ p = (P j).coordinates.point w.1)
      {a b : ℕ} {A : Cut (P.curve j w.1) a b} {i : Fin b} (Z₀ : Evaluation.Place A i),
      Z₀.point ≫ pullback.fst pr ((P j).coordinates.point w.1) = (B₀ r) w →
      ∀ {a' b' : ℕ} {X₀ : Triple (P.curve j w.1)} (C : Data X₀ a' b')
        (q : PowerPair G), Presents h q C → Apart C.cubic A → Apart C.quad A →
        H.coefficient q.cubic r w ≠ 0 ∧ H.coefficient q.quad r w ≠ 0 := by
  filter_upwards [H.near_place_read r] with w hw h a b A i Z₀ hz a' b' X₀ C q hc ha hb
  obtain ⟨l,c,hL,hn,hc'⟩ := hw h Z₀ hz
  exact ⟨Z₀.nonzero_read hL hr hn (by decide : 2 ≤ 3) (C := C.cubic)
      ⟨ha.right,ha.left⟩ (hc' q.cubic C.cubic hc.1),
    Z₀.nonzero_read hL hr hn le_rfl (C := C.quad)
      ⟨hb.right,hb.left⟩ (hc' q.quad C.quad hc.2)⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
