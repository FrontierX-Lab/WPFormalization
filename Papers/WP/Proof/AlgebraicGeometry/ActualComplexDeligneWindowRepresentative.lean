import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneStableWindow

/-! Choose one framed display whose potential germ persists at arbitrary cutoff widths. -/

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

variable {k₀ : DetFrames P}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x}
    {W : NormalWindow k₀ j} (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)

include hW in
theorem window_representative (J : FrameGauge S R hx M.p M.point M.projects he hY hZ m)
    (ht : S.Isolates (windowSites hw)) :
    ∃ (A : Relative.Curvature (U)) (g f : Relative.Field (U)),
      S.Framed R hx he hY hZ m A ∧ (U).Separate g A f ∧
      ∀ b : ℝ, ∃ (g' f' : Relative.Field (U)) (φ : ℝ → ℝ),
        (U).Separate g' A f' ∧ Retains φ b ∧ J.Follows (main M.seed.terms) g' φ ∧
        J.Follows (other M.seed.terms) f' φ ∧
        (Display.full g A f).potential =ᶠ[𝓝 x] (Display.full g' A f').potential := by
  let _ := M.open_map
  obtain ⟨A,hA⟩ := S.nearby_curvature R hx he hY hZ m
  obtain ⟨B₁,hB⟩ := stable_window hW hw M.projects J ht hA
  have ha := Framed.reading S R hx he hY hZ m hA
  obtain ⟨η,_,_,_,hm,g,f,hsep,hg,hf⟩ := J.wide B₁ (k₀ j) M.high M.seed A ha
  refine ⟨A,g,f,hA,hsep,?_⟩
  intro b
  obtain ⟨φ,_,_,_,hn,g',f',hs',hg',hf'⟩ := J.wide (max b B₁) (k₀ j) M.high M.seed A ha
  have hh : Retains φ (max b B₁) := hn
  have hq := hh.mono (le_max_right b B₁)
  exact ⟨g',f',φ,hs',hh.mono (le_max_left _ _),hg',hf',
    hB g f g' f' η η φ φ hg hf hg' hf' hm hm hq hq⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
