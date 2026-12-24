import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMatchRoots
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormalizedTransport

/-! Match the four labels of each nearby solution to the same analytic tracks. -/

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

omit [IsOpenImmersion p] [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground] [Smooth (P.curve j x).prestable.projection] in
theorem auxiliary_lengths {a b : ℕ} {c : ℂ} {X₀ : Triple (C₀)} (E : Resolved X₀ a b c) :
    E.s = a ∧ E.t = b := by
  obtain ⟨A,_,_⟩ := Normalized.columns X₀ E.hH E.hI
  exact Split.counts A E.norm.data (Iso.refl _)

def Matches {a b b' : ℕ} {A : Cut (C₀) a b} {L₁ : Labels S A}
    {v : Fin S.size → Model d × ℂ → ℂ} (J : Tracks L₁ x v)
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (y : Model d) (E : Cut (P.curve j y) a b') : Prop :=
  ∃ (e₀ : Fin b' ≃ Fin b) (Z₀ : ∀ i, Evaluation.Place E i), ∀ i,
    (Z₀ i).point ≫ pullback.fst pr ((P j).coordinates.point y) =
      (S.patch (L₁.index (e₀ i))).familyPoint R hx he hY hZ (y, J.root (e₀ i) y)

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j} (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)

local notation "q₀" => NormalWindow.solution W x hw

omit [IsOpenImmersion p] in
include hW in
theorem matched_window
    (h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y)
    (J : FrameGauge S R hx M.p M.point h he hY hZ m)
    {L₁ : Labels S (q₀).norm.data.cubic} {L₂ : Labels S (q₀).norm.data.quad}
    {L₃ : Labels S (q₀).H} {L₄ : Labels S (q₀).I}
    (J₁ : Tracks L₁ x (J.coefficient (main M.seed.terms).cubic))
    (J₂ : Tracks L₂ x (J.coefficient (main M.seed.terms).quad))
    (J₃ : Tracks L₃ x (J.coefficient (other M.seed.terms).cubic))
    (J₄ : Tracks L₄ x (J.coefficient (other M.seed.terms).quad)) :
    ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ W.domain,
      let q := W.solution y hy
      Matches J₁ R hx he hY hZ y q.norm.data.cubic ∧
      Matches J₂ R hx he hY hZ y q.norm.data.quad ∧
      Matches J₃ R hx he hY hZ y q.H ∧ Matches J₄ R hx he hY hZ y q.I := by
  let _ := M.open_map
  filter_upwards [W.isOpen.eventually_mem hw,
    J.match_roots (main M.seed.terms).cubic J₁ (by decide),
    J.match_roots (main M.seed.terms).quad J₂ (by decide),
    J.match_roots (other M.seed.terms).cubic J₃ (by decide),
    J.match_roots (other M.seed.terms).quad J₄ (by decide)]
    with y hy h₁ h₂ h₃ h₄
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hW.geometric y hy
  obtain ⟨e₁,e₂,e₃,e₄⟩ := hW.equations y hy
  have hp := hW.projects y hy
  let q := W.solution y hy
  let Y₀ := (k₀ j).read ((P j).coordinates.point y)
  have hi := auxiliary_lengths (P := P) (j := j) (x := y) q
  have hi' := auxiliary_lengths (P := P) (j := j) (x := x) (q₀)
  exact ⟨hy,
    h₁ hp _ rfl e₁ Y₀ q.norm.allowed.cubic g₁,
    h₂ hp _ rfl e₂ Y₀ q.norm.allowed.quad g₂,
    h₃ hp _ (hi.1.trans hi'.1.symm) e₃ Y₀ q.hH g₃,
    h₄ hp _ (hi.2.trans hi'.2.symm) e₄ Y₀ q.hI g₄⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
