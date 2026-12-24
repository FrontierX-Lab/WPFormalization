import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyPlace

/-! Match the prescribed enumeration on each nearby fibre with the analytic roots. -/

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

theorem match_roots {a b : ℕ} (v : actualStablePowerPiece G a)
    {A : Cut (C₀) a b} {L₁ : Labels S A} (J : Tracks L₁ x (H.coefficient v)) (ha : 0 < a) :
    ∀ᶠ y in 𝓝 x, ∀ (h : s y ≫ p = (P j).coordinates.point y)
      {b' : ℕ} (C : Cut (P.curve j y) a b'), b' = b →
      specializeAt base p (s y) h v.val = C.eqn →
      Triple (P.curve j y) → Good C → Evaluation.Geometric C →
      ∃ (e₀ : Fin b' ≃ Fin b) (Z₀ : ∀ i, Evaluation.Place C i),
        ∀ i, (Z₀ i).point ≫ pullback.fst pr ((P j).coordinates.point y) =
          (B₀ (L₁.index (e₀ i))) (y, J.root (e₀ i) y) := by
  have hn (i : Fin b) : Tendsto (fun y => (y, J.root i y)) (𝓝 x) (𝓝 (x, (0 : ℂ))) := by
    rw [← J.origin i]
    exact tendsto_id.prodMk_nhds (J.analytic i).continuousAt.tendsto
  have hm (i) := (hn i).eventually (H.nearby_place v (L₁.index i))
  have hh := J.family_injective (R := R) (hx := hx) (he := he) (hY := hY) (hZ := hZ)
  filter_upwards [eventually_all.mpr hm,eventually_all.mpr J.equation,hh]
    with y hy hq hi h b' C hb hc X hg ht
  subst b'
  let Z₀ (i : Fin b) : Evaluation.Place C i := Classical.choice (Evaluation.place hr hg i)
  have hf (i : Fin b) : ∃ j' : Fin b,
      (Z₀ j').point ≫ pullback.fst pr ((P j).coordinates.point y) =
        (B₀ (L₁.index i)) (y, J.root i y) := by
    have heq := (hq i).2 _ (ball_subset_closedBall (hq i).1)
    rw [sub_self,zero_mul] at heq
    obtain ⟨z,hz,he'⟩ := hy i heq h C hc ha X hg ht
    rw [Evaluation.support_eq Z₀ X hr hg ha ht] at hz
    obtain ⟨j',rfl⟩ := hz
    exact ⟨j',he'⟩
  choose f hf' using hf
  have hfi : Function.Injective f := by
    intro i l hil
    apply hi
    exact (hf' i).symm.trans (hil.symm ▸ hf' l)
  let e₀ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  refine ⟨e₀.symm,Z₀,?_⟩
  intro i
  have hu : f (e₀.symm i) = i := e₀.apply_symm_apply i
  have hh' := hf' (e₀.symm i)
  rw [hu] at hh'
  exact hh'

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
