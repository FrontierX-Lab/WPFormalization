import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMovingDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameVanish
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameMoving

/-! Every lifted power is either a unit or has one simple moving root on an isolated disk. -/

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


open Deligne Deligne.Symbol Moving
variable [IsOpenImmersion p] {r : Fin S.size}

local notation "U₀" => specialization p s hs
local notation "C₀" => Pieces.curve P j x

open Division

def coefficient {a : ℕ} (v : actualStablePowerPiece G a) (r : Fin S.size)
    (w : Model d × ℂ) := H.scaled r v ((L r) w)

theorem isolated {a b : ℕ} (v : actualStablePowerPiece G a)
    (C : Cut (C₀) a b) (hv : (U₀) v.val = C.eqn) (ha : 0 < a)
    (X : Triple (C₀)) (h : Good C) (hg : Evaluation.Geometric C)
    (hu : S.Isolates (Evaluation.support C)) (r : Fin S.size) :
    ((S.disk r).point 0 ∈ Evaluation.support C ∧
      RootNear (H.coefficient v r) x (S.disk r).small.r) ∨
    ((S.disk r).point 0 ∉ Evaluation.support C ∧
      UnitNear (H.coefficient v r) x (S.disk r).small.r) := by
  have hk := closedBall_subset_ball (x := (0 : ℂ)) (S.disk r).small_lt
  have hf (z) (hz : z ∈ closedBall (0 : ℂ) (S.disk r).small.r) :
      AnalyticAt ℂ (H.coefficient v r) (x,z) := by
    have hm := ball_subset_closedBall (hk hz)
    exact (H.scaled_analytic hm v).comp_of_eq ((D r).sheet_near R hx he hY hZ hm).1
      ((D r).sheet_at R hx he hY hZ hm)
  have ht (z) (hz : z ∈ closedBall (0 : ℂ) (S.disk r).small.r)
      (hw : H.coefficient v r (x,z) = 0) :
      z = 0 ∧ (S.disk r).point 0 ∈ Evaluation.support C := by
    have hp := (H.scaled_support v C hv ha X h hg (hk hz)).mp hw
    have heq := hu r z (ball_subset_closedBall (hk hz)) hp
    exact ⟨heq,heq ▸ hp⟩
  by_cases h₀ : (S.disk r).point 0 ∈ Evaluation.support C
  · refine Or.inl ⟨h₀,root_near (S.disk r).small.pos hf (fun z hz hn hw => hn (ht z hz hw).1) ?_⟩
    obtain ⟨i,A,hp⟩ := h₀
    exact H.scaled_moving v C hv ha A hg hp.symm
  exact Or.inr ⟨h₀,unit_along_compact (isCompact_closedBall _ _) hf
    (fun z hz hw => h₀ (ht z hz hw).2)⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
