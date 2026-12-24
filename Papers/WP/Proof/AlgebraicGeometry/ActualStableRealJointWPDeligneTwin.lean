import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneShift

/-! The lifted equations force one of the two rational frames to work in both metrics. -/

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

variable {S R hx p s hs he hY hZ m m'} [IsOpenImmersion p]
    (H : FrameGauge S R hx p s hs he hY hZ m)
    (T : FrameGauge S R hx p s hs he hY hZ m')

theorem common_nonzero {a b c d' : ℕ} {X₀ : Triple (C₀)}
    (v q : PowerPair G) (A : Data X₀ a b) (C : Data X₀ c d')
    (ha : Presents hs.self_of_nhds v A) (hc : Presents hs.self_of_nhds q C)
    (hA : Evaluation.SimplePair A) (hC : Evaluation.SimplePair C)
    (h : A.Allowed C.cubic C.quad)
    : ∀ r z, z ∈ (K r) →
      (H.scaled r v.cubic ((L r) (x, z)) ≠ 0 ∧ H.scaled r v.quad ((L r) (x, z)) ≠ 0) ∨
      (H.scaled r q.cubic ((L r) (x, z)) ≠ 0 ∧ H.scaled r q.quad ((L r) (x, z)) ≠ 0)  := by
    intro r z hz
    obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
    rw [(D r).sheet_at R hx he hY hZ hz]
    simp only [Ne,H.scaled_zero hz hi]
    have h₃ := avoid_lifts (v := v.cubic) (w := q.cubic)
      ha.1 hc.1 (by decide) (by decide) X₀ hA.goodC hC.goodC
      hA.cubic hC.cubic h.cc hz hi
    have h₄ := avoid_lifts (v := v.cubic) (w := q.quad)
      ha.1 hc.2 (by decide) (by decide) X₀ hA.goodC hC.goodQ
      hA.cubic hC.quad h.cq hz hi
    have h₅ := avoid_lifts (v := v.quad) (w := q.cubic)
      ha.2 hc.1 (by decide) (by decide) X₀ hA.goodQ hC.goodC
      hA.quad hC.cubic h.qc hz hi
    have h₆ := avoid_lifts (v := v.quad) (w := q.quad)
      ha.2 hc.2 (by decide) (by decide) X₀ hA.goodQ hC.goodQ
      hA.quad hC.quad h.qq hz hi
    have aux {p q r s : Prop} (h₁ : p ∨ r) (h₂ : p ∨ s) (h₃ : q ∨ r)
        (h₄ : q ∨ s) : (p ∧ q) ∨ (r ∧ s) := by
      clear * - h₁ h₂ h₃ h₄
      tauto
    exact aux h₃ h₄ h₅ h₆

theorem common_twin {a b c d' : ℕ} {X₀ : Triple (C₀)}
    (hT : T.b = H.b) (v q : PowerPair G) (A : Data X₀ a b) (C : Data X₀ c d')
    (ha : Presents hs.self_of_nhds v A) (hc : Presents hs.self_of_nhds q C)
    (hA : Evaluation.SimplePair A) (hC : Evaluation.SimplePair C)
    (h : A.Allowed C.cubic C.quad)
    : ∀ r z, z ∈ (K r) →
      Twin m m' (At r) (H.value v r) (T.value v r) ((L r) (x, z)) ∨
      Twin m m' (At r) (H.value q r) (T.value q r) ((L r) (x, z)) := by
  intro r z hz
  have eqv (w : PowerPair G) : T.value w r =
      quotientLog m' (At r) (H.scaled r w.cubic) (H.scaled r w.quad) := by
    unfold FrameGauge.value
    apply congrArg₂ (quotientLog m' (At r))
    · funext y
      rw [FrameGauge.scaled, FrameGauge.scaled, hT]
    funext y
    rw [FrameGauge.scaled, FrameGauge.scaled, hT]
  rw [eqv v, eqv q, (D r).sheet_at R hx he hY hZ hz]
  have ht := common_nonzero H v q A C ha hc hA hC h r z hz
  rw [(D r).sheet_at R hx he hY hZ hz] at ht
  rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (Twin.quotient ((D r).lands z) (H.scaled_analytic hz _)
      (H.scaled_analytic hz _) h₁ h₂)
  exact Or.inr (Twin.quotient ((D r).lands z) (H.scaled_analytic hz _)
    (H.scaled_analytic hz _) h₁ h₂)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
