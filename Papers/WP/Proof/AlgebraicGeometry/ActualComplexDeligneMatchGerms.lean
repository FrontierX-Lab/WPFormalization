import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMatchValues
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneClippedRatio

/-! The matched labels evaluate a difference of clipped sections at their true positions. -/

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

open Plane

local notation "raw₀" g₁:max q:max i:max =>
  Plane.raw (g₁ i) (coefficient H (PowerPair.cubic q) i) (coefficient H (PowerPair.quad q) i)

theorem along_root {a b c : ℕ} {A₀ : Cut (C₀) a b} {L₁ : Labels S A₀}
    {v : Fin S.size → Model d × ℂ → ℂ} (J : Tracks L₁ x v) (q : actualStablePowerPiece G c) :
    ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (H.coefficient q (L₁.index i)) (y, J.root i y) := by
  apply eventually_all.mpr
  intro i
  have hn : Tendsto (fun y => (y, J.root i y)) (𝓝 x) (𝓝 (x, (0 : ℂ))) := by
    rw [← J.origin i]
    exact tendsto_id.prodMk_nhds (J.analytic i).continuousAt.tendsto
  let r := L₁.index i
  have hz := mem_closedBall_self (x := (0 : ℂ)) (S.disk r).pos.le
  have ha : AnalyticAt ℂ (H.coefficient q r) (x, 0) :=
    (H.scaled_analytic hz q).comp_of_eq ((D r).sheet_near R hx he hY hZ hz).1
      ((D r).sheet_at R hx he hY hZ hz)
  exact hn.eventually ha.eventually_analyticAt

theorem match_germs {a b : ℕ} {A₀ : Cut (C₀) a b} {L₁ : Labels S A₀}
    {v : Fin S.size → Model d × ℂ → ℂ} (J : Tracks L₁ x v) (q q' : PowerPair G)
    {g₁ : Fin S.size → Model d × ℂ → ℝ} (hg : ∀ i, Continuous (g₁ i)) :
    ∀ᶠ y in 𝓝 x, ∀ (h : s y ≫ p = (P j).coordinates.point y)
      {b' : ℕ} (A : Cut (P.curve j y) a b'), Matches J R hx he hY hZ y A →
      ∃ e₀ : Fin b' ≃ Fin b, ∀ {a' c' : ℕ} {X₀ : Triple (P.curve j y)}
        (C E : Data X₀ a' c'), Presents h q C → Presents h q' E →
        Apart C.cubic A → Apart C.quad A → Apart E.cubic A → Apart E.quad A →
        ∀ (w f f' : Fin S.size → ℂ → ℝ) (φ ψ : ℝ → ℝ),
        (∀ i, Clipped (w i) (f i) φ (raw₀ g₁ q i) y) →
        (∀ i, Clipped (w i) (f' i) ψ (raw₀ g₁ q' i) y) →
        (∀ l, J.root l y ∈ tsupport (w (L₁.index l))) →
        (∀ l, φ =ᶠ[𝓝 ((raw₀ g₁ q (L₁.index l)) (y, J.root l y))] id) →
        (∀ l, ψ =ᶠ[𝓝 ((raw₀ g₁ q' (L₁.index l)) (y, J.root l y))] id) →
        ∀ i, AtValue ((f - f') (L₁.index (e₀ i))) (J.root (e₀ i) y) (relative C E A i) := by
  filter_upwards [H.match_values J,H.along_root J q.cubic,H.along_root J q.quad,
    H.along_root J q'.cubic,H.along_root J q'.quad] with y hy h₁ h₂ h₃ h₄ h b' A hm
  obtain ⟨e₀,he'⟩ := hy h A hm
  refine ⟨e₀,?_⟩
  intro a' c' X₀ C E hc hd ha hb h₅ h₆ w f f' φ ψ hf hf' hw hφ hψ i
  obtain ⟨h₀,hn,ht,hu,hs⟩ := he' C E q q' hc hd ha hb h₅ h₆ i
  exact Clipped.ratio (hf _) (hf' _) (hg _) (hw (e₀ i)) (h₁ _) (h₂ _) (h₃ _) (h₄ _)
    hn ht hu hs (hφ _) (hψ _) h₀

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
