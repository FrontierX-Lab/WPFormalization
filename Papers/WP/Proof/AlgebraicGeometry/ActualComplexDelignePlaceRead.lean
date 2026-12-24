import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointRatio

/-! All powers at a nearby place have the same invertible frame multiplier. -/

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

theorem near_multiplier (r : Fin S.size) :
    ∀ᶠ w in 𝓝 (x, (0 : ℂ)), ∀ i : Fin I, inFrame G ((t r) ((L r) w)) i →
      H.b r i ((L r) w) ≠ 0 := by
  have hz := mem_closedBall_self (x := (0 : ℂ)) (S.disk r).pos.le
  obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a 0))
  have hl := ((D r).sheet_near R hx he hY hZ hz).1.continuousAt.tendsto
  rw [(D r).sheet_at R hx he hY hZ hz] at hl
  have hn := (H.analytic r 0 hz i hi).continuousAt.eventually_ne (H.nonzero r 0 hz i hi)
  filter_upwards [hl.eventually (H.transition r 0 hz i hi),hl.eventually hn,
    hl.eventually ((D r).near_frame R hx p s hs hz hi)] with w hw hn' hi' l hl'
  rw [hw l hl']
  exact mul_ne_zero (turn_ne hi' hl') hn'

theorem near_place_read (r : Fin S.size) :
    ∀ᶠ w in 𝓝 (x, (0 : ℂ)), ∀ (h : s w.1 ≫ p = (P j).coordinates.point w.1)
      {a b : ℕ} {A : Cut (P.curve j w.1) a b} {i : Fin b} (Z₀ : Evaluation.Place A i),
      Z₀.point ≫ pullback.fst pr ((P j).coordinates.point w.1) = (B₀ r) w →
      ∃ (l : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase (P.curve j w.1)).size)
        (c : ℂ), inFrame (P.curve j w.1) Z₀.point l ∧ c ≠ 0 ∧
        ∀ {a' b' : ℕ} (v : actualStablePowerPiece G a') (C : Cut (P.curve j w.1) a' b'),
          specializeAt base p (s w.1) h v.val = C.eqn →
          H.coefficient v r w =
            c ^ a' * u (P.curve j w.1) ⟨C.eqn, C.grade⟩ l Z₀.point := by
  have hz := mem_closedBall_self (x := (0 : ℂ)) (S.disk r).pos.le
  filter_upwards [H.near_multiplier r,(D r).along_sheet R hx p s hs he hY hZ hz]
    with w hw hl h a b A i Z₀ hZ₀
  let k₀ := (inFrame.exists_at G ((t r) ((L r) w))).choose
  have hi : inFrame G ((t r) ((L r) w)) k₀ :=
    (inFrame.exists_at G ((t r) ((L r) w))).choose_spec
  obtain ⟨l,hL⟩ := inFrame.exists_at (P.curve j w.1) Z₀.point
  obtain ⟨c,hn,hc⟩ := point_comparison base p (s w.1) h (hl.1.trans hZ₀.symm) hi hL
  refine ⟨l,_,hL,div_ne_zero (hw k₀ hi) hn,?_⟩
  intro a' b' v C hv
  change H.b r k₀ ((L r) w) ^ a' * u G v k₀ ((t r) ((L r) w)) = _
  rw [hc v C hv,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn)]

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
