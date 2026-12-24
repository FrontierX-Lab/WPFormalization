import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneResidualWindow

/-! A compactly truncated logarithm yields a field without a cutoff radius assumption. -/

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

open Plane InnerProductSpace

local notation "raw₀" g₁:max q:max i:max =>
  Plane.raw (g₁ i) (coefficient H (PowerPair.cubic q) i) (coefficient H (PowerPair.quad q) i)

local notation "W₀" i => Relative.Cover.weight (U) i i


open Relative.Density

theorem unrestricted_lifts {a b c d' : ℕ} {X₀ : Triple (C₀)}
    (v q : PowerPair G) (A : Data X₀ a b) (C : Data X₀ c d')
    (ha : Presents hs.self_of_nhds v A) (hc : Presents hs.self_of_nhds q C)
    (hA : Evaluation.SimplePair A) (hC : Evaluation.SimplePair C)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (h₀ : η 0 = 0) :
    ∃ g f : Relative.Field (U), H.Follows v g η ∧ H.Follows q f η := by
  have h₁ := H.equations v (fun _ _ hz _ hi =>
    avoid_lifts (v := v.cubic) (w := v.quad)
      ha.1 ha.2 (by decide) (by decide) X₀ hA.goodC hA.goodQ
      hA.cubic hA.quad hA.apart hz hi)
  have h₂ := H.equations q (fun _ _ hz _ hi =>
    avoid_lifts (v := q.cubic) (w := q.quad)
      hc.1 hc.2 (by decide) (by decide) X₀ hC.goodC hC.goodQ
      hC.cubic hC.quad hC.apart hz hi)
  obtain ⟨g,hg⟩ := S.cut_field R hx he hY hZ m (H.value v)
    (S.equations_compatible R hx he hY hZ m h₁) hη hk h₀
  obtain ⟨f,hf⟩ := S.cut_field R hx he hY hZ m (H.value q)
    (S.equations_compatible R hx he hY hZ m h₂) hη hk h₀
  exact ⟨g,f,hg,hf⟩

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j} (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)

include hW hw in
theorem unrestricted_window
    (h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y)
    (J : FrameGauge S R hx M.p M.point h he hY hZ m)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (h₀ : η 0 = 0) :
    ∃ g f : Relative.Field (U),
      J.Follows (main M.seed.terms) g η ∧ J.Follows (other M.seed.terms) f η := by
  let _ := M.open_map
  let q := W.solution x hw
  have hg := hW.geometric x hw
  obtain ⟨C,hC,hc₁,hc₂,_,_⟩ := hg.pair
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hW.equations x hw
  exact J.unrestricted_lifts (main M.seed.terms) (other M.seed.terms) q.norm.data C
    ⟨h₁,h₂⟩ ⟨h₃.trans hc₁.symm,h₄.trans hc₂.symm⟩ (Evaluation.SimplePair.realized hg) hC
    η hη hk h₀

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
