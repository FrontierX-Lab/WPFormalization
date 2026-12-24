import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRootInjection

/-! A moving analytic root specializes to a zero of the actual cut on the nearby fibre. -/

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

theorem near_zero {a : ℕ} (v : actualStablePowerPiece G a) (r : Fin S.size) :
    ∀ᶠ w in 𝓝 (x, (0 : ℂ)), H.coefficient v r w = 0 →
      ∃ i : Fin I, inFrame G ((t r) ((L r) w)) i ∧ u G v i ((t r) ((L r) w)) = 0 := by
  have hz := mem_closedBall_self (x := (0 : ℂ)) (S.disk r).pos.le
  obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a 0))
  have hl := ((D r).sheet_near R hx he hY hZ hz).1.continuousAt.tendsto
  rw [(D r).sheet_at R hx he hY hZ hz] at hl
  have hn := (H.analytic r 0 hz i hi).continuousAt.eventually_ne (H.nonzero r 0 hz i hi)
  filter_upwards [hl.eventually (H.scaled_germ hz hi v),hl.eventually hn,
    hl.eventually ((D r).near_frame R hx p s hs hz hi)] with w hw hn' hi' he
  exact ⟨i,hi',(mul_eq_zero_iff_left (pow_ne_zero _ hn')).mp (hw.symm.trans he)⟩

theorem nearby_place {a : ℕ} (v : actualStablePowerPiece G a) (r : Fin S.size) :
    ∀ᶠ w in 𝓝 (x, (0 : ℂ)), H.coefficient v r w = 0 →
      ∀ (h : s w.1 ≫ p = (P j).coordinates.point w.1)
      {b : ℕ} (A : Cut (P.curve j w.1) a b),
      specializeAt base p (s w.1) h v.val = A.eqn → 0 < a →
      Triple (P.curve j w.1) → Good A → Evaluation.Geometric A →
      ∃ z ∈ Evaluation.support A, z ≫ pullback.fst pr ((P j).coordinates.point w.1) = (B₀ r) w := by
  have hz := mem_closedBall_self (x := (0 : ℂ)) (S.disk r).pos.le
  filter_upwards [H.near_zero v r,(D r).family_base R hx he hY hZ hz,
    (D r).along_sheet R hx p s hs he hY hZ hz] with w hw hb hl hv h b A hA ha X hg ht
  let z : Point (P.curve j w.1).prestable.curve :=
    pullback.lift ((B₀ r) w) (𝟙 _) (hb.trans (Category.id_comp _).symm)
  have h₁ : z ≫ pullback.fst pr ((P j).coordinates.point w.1) = (B₀ r) w :=
    pullback.lift_fst _ _ _
  have h₂ : z ≫ (P.curve j w.1).prestable.projection = 𝟙 _ := pullback.lift_snd _ _ _
  obtain ⟨i,hi,hi'⟩ := hw hv
  obtain ⟨l,hL⟩ := inFrame.exists_at (P.curve j w.1) z
  obtain ⟨c,_,hc⟩ := point_comparison base p (s w.1) h (hl.1.trans h₁.symm) hi hL
  have hn := hc v A hA
  rw [hi',mul_zero] at hn
  exact ⟨z,Evaluation.support_of_read_zero X hr hg ha ht h₂ hL hn,h₁⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
