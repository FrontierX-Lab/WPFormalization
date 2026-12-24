import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneTwinWindow

/-! The Deligne anomaly for one solution over any system isolating the old markings. -/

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

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}
    (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)

theorem window_shift [Smooth (cartesianStableFamily base M.p).prestable.projection]
    (hS : S.Isolates (Set.range (C₀).prestable.marks))
    {A A' : Relative.Curvature (U)} (ha : S.Framed R hx he hY hZ m A)
    (ha' : S.Framed R hx he hY hZ m' A') :
    smoothHeight R hx he hY hZ m' F (hW.geometric x hw) =
      smoothHeight R hx he hY hZ m F (hW.geometric x hw) +
        S.shiftEnergy R hx he hY hZ m m' A A' := by
  let _ := M.open_map
  have h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y :=
    (W.isOpen.eventually_mem hw).mono (fun y hy => hW.projects y hy)
  let H := S.isolatedGauge R hx M.p M.point h he hY hZ m hS
  let T := S.isolatedGauge R hx M.p M.point h he hY hZ m' hS
  obtain ⟨r, hr⟩ := S.wide_value R hx he hY hZ m hW hw hS h ha
  obtain ⟨t₀, ht⟩ := S.wide_value R hx he hY hZ m' hW hw hS h ha'
  obtain ⟨b, hb⟩ := S.shifted_height R hx he hY hZ m m' ha ha' _ _ _ _
    (S.twin_window R hx he hY hZ m m' hW hw h H T rfl)
  obtain ⟨η, hη, hk, h₀, hv⟩ := Relative.scalar_cutoff (max (max r t₀) b + 1)
  have hu : Retains η (max (max r t₀) b) := fun _ h' => hv _ (h'.trans_lt (lt_add_one _))
  obtain ⟨f, g, hf, hg, hf'⟩ :=
    hr η hη hk h₀ (hu.mono ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨v, w, hv, hw', hv'⟩ :=
    ht η hη hk h₀ (hu.mono ((le_max_right _ _).trans (le_max_left _ _)))
  exact hv'.symm.trans ((hb η (hu.mono (le_max_right _ _)) f g v w hf hg hv hw').trans
    (congrArg (· + _) hf'))

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
