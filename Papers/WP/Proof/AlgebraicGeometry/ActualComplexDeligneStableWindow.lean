import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePairedColumns

/-! A normalized fitted window has a well-defined energy germ for every sufficiently wide cutoff. -/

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


open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ


local notation "C₀" => Pieces.curve P j x
local notation "B₀" i => Patch.familyPoint (D i) R hx he hY hZ
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

open Plane InnerProductSpace

local notation "raw₀" g₁:max q:max i:max =>
  Plane.raw (g₁ i) (coefficient H (PowerPair.cubic q) i) (coefficient H (PowerPair.quad q) i)

local notation "W₀" i => Relative.Cover.weight (U) i i


open Relative.Density

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j} (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)

include hW in
theorem stable_window
    (h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y)
    (J : FrameGauge S R hx M.p M.point h he hY hZ m)
    (ht : S.Isolates (windowSites hw))
    {A₀ : Relative.Curvature (U)} (hA₀ : S.Framed R hx he hY hZ m A₀) :
    ∃ B₁ : ℝ, ∀ (g f g' f' : Relative.Field (U)) (η φ η' φ' : ℝ → ℝ),
      J.Follows (main M.seed.terms) g η → J.Follows (other M.seed.terms) f φ →
      J.Follows (main M.seed.terms) g' η' → J.Follows (other M.seed.terms) f' φ' →
      Retains η B₁ → Retains φ B₁ → Retains η' B₁ → Retains φ' B₁ →
      (Display.full g A₀ f).potential =ᶠ[𝓝 x] (Display.full g' A₀ f').potential := by
  let _ := M.open_map
  let q := W.solution x hw
  have hg := hW.geometric x hw
  obtain ⟨C,hC,hc₁,hc₂,hL,hq⟩ := hg.pair
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hW.equations x hw
  have hi : S.Isolates (Evaluation.locus q.norm.data) :=
    fun i z hz hu => ht i z hz (Or.inl (Or.inl (Or.inl hu)))
  have hj : S.Isolates (Evaluation.locus C) := by
    rw [hL]
    intro i z hz hu
    apply ht i z hz
    exact hu.elim (fun h => Or.inl (Or.inl (Or.inr h))) (fun h => Or.inl (Or.inr h))
  obtain ⟨B₁,hB⟩ := J.stable_pair (main M.seed.terms) (other M.seed.terms) q.norm.data C
    ⟨h₁,h₂⟩ ⟨h₃.trans hc₁.symm,h₄.trans hc₂.symm⟩ hq
    (Evaluation.SimplePair.realized hg) hC hi hj hA₀
  refine ⟨B₁,?_⟩
  intro g f g' f' η φ η' φ' h₀ hf h₀' hf' hη hφ hη' hφ'
  filter_upwards [W.isOpen.eventually_mem hw,
    hB g f g' f' η φ η' φ' h₀ hf h₀' hf' hη hφ hη' hφ'] with y hy hb
  have hg' := hW.geometric y hy
  obtain ⟨C',hC',ha₁,ha₂,_,hq'⟩ := hg'.pair
  obtain ⟨e₁,e₂,e₃,e₄⟩ := hW.equations y hy
  exact hb (hW.projects y hy) (W.solution y hy).norm.data C'
    (Evaluation.SimplePair.realized hg') hC'
    ⟨e₁,e₂⟩ ⟨e₃.trans ha₁.symm,e₄.trans ha₂.symm⟩ hq'

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
