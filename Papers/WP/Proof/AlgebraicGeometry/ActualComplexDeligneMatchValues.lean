import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyRatio

/-! An exact label correspondence determines every center value on these nearby fibres. -/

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

theorem match_values {a b : ℕ} {A₀ : Cut (C₀) a b} {L₁ : Labels S A₀}
    {v : Fin S.size → Model d × ℂ → ℂ} (J : Tracks L₁ x v) :
    ∀ᶠ y in 𝓝 x, ∀ (h : s y ≫ p = (P j).coordinates.point y)
      {b' : ℕ} (A : Cut (P.curve j y) a b'), Matches J R hx he hY hZ y A →
      ∃ e₀ : Fin b' ≃ Fin b, ∀ {a' c' : ℕ} {X₀ : Triple (P.curve j y)}
        (C E : Data X₀ a' c') (q q' : PowerPair G), Presents h q C → Presents h q' E →
        Apart C.cubic A → Apart C.quad A → Apart E.cubic A → Apart E.quad A →
        ∀ i, let r := L₁.index (e₀ i)
             let w := (y, J.root (e₀ i) y)
             H.sectionRatio q r w / H.sectionRatio q' r w = relative C E A i ∧
               H.coefficient q.cubic r w ≠ 0 ∧ H.coefficient q.quad r w ≠ 0 ∧
               H.coefficient q'.cubic r w ≠ 0 ∧ H.coefficient q'.quad r w ≠ 0 := by
  have hn (i : Fin b) : Tendsto (fun y => (y, J.root i y)) (𝓝 x) (𝓝 (x, (0 : ℂ))) := by
    rw [← J.origin i]
    exact tendsto_id.prodMk_nhds (J.analytic i).continuousAt.tendsto
  have h₁ (i) := (hn i).eventually (H.near_ratio (L₁.index i))
  have h₂ (i) := (hn i).eventually (H.near_nonzero (L₁.index i))
  filter_upwards [eventually_all.mpr h₁,eventually_all.mpr h₂] with y hy hz h b' A hm
  obtain ⟨e₀,Z₀,he'⟩ := hm
  refine ⟨e₀,?_⟩
  intro a' c' X₀ C E q q' hc hd h₃ h₄ h₅ h₆ i
  have hj := hz (e₀ i) h (Z₀ i) (he' i) (a' := a') (b' := c') (X₀ := X₀)
  exact ⟨hy (e₀ i) h (Z₀ i) (he' i) C E q q' hc hd,
    (hj C q hc h₃ h₄).1,(hj C q hc h₃ h₄).2,hj E q' hd h₅ h₆⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
