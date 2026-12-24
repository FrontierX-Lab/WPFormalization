import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneClosedAvoid

/-! Any two disjoint lifted pairs give compatible separated fields in the chosen frame. -/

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

private theorem regular_alternative {a b c d : Prop}
    (h₁ : a ∨ c) (h₂ : a ∨ d) (h₃ : b ∨ c) (h₄ : b ∨ d) :
    (a ∧ b) ∨ (c ∧ d) := by
  tauto

theorem lifted_pair {a b c d' : ℕ} {X₀ : Triple (C₀)}
    (v q : PowerPair G) (A : Data X₀ a b) (C : Data X₀ c d')
    (ha : Presents hs.self_of_nhds v A) (hc : Presents hs.self_of_nhds q C)
    (hA : Evaluation.SimplePair A) (hC : Evaluation.SimplePair C)
    (h : A.Allowed C.cubic C.quad)
    {K₁ : Relative.Curvature (U)} (hh : S.Framed R hx he hY hZ m K₁) (b₀ : ℝ) :
    ∃ (φ : ℝ → ℝ) (f g : Relative.Field (U)), Retains φ b₀ ∧ (U).Separate f K₁ g ∧
      H.Follows v f φ ∧ H.Follows q g φ := by
  have h₁ := H.equations v (fun _ _ hz _ hi =>
    avoid_lifts (v := v.cubic) (w := v.quad)
      ha.1 ha.2 (by decide) (by decide) X₀ hA.goodC hA.goodQ
      hA.cubic hA.quad hA.apart hz hi)
  have h₂ := H.equations q (fun _ _ hz _ hi =>
    avoid_lifts (v := q.cubic) (w := q.quad)
      hc.1 hc.2 (by decide) (by decide) X₀ hC.goodC hC.goodQ
      hC.cubic hC.quad hC.apart hz hi)
  have hp (r z) (hz : z ∈ (K r)) :
      (H.scaled r v.cubic ((L r) (x, z)) ≠ 0 ∧ H.scaled r v.quad ((L r) (x, z)) ≠ 0) ∨
      (H.scaled r q.cubic ((L r) (x, z)) ≠ 0 ∧ H.scaled r q.quad ((L r) (x, z)) ≠ 0) := by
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
    exact regular_alternative h₃ h₄ h₅ h₆
  obtain ⟨φ,_,_,_,hφ,f,g,hs',hf,hg⟩ :=
    S.wide_equations R hx he hY hZ m b₀ h₁ h₂ hp K₁
      (Framed.reading S R hx he hY hZ m hh)
  exact ⟨φ,f,g,hφ,hs',hf,hg⟩

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
