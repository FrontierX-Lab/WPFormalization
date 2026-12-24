import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameFour

/-! Realize the nearby integral and all four analytic divisor tracks of a fitted window. -/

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


open Plane Relative.Density

local notation "C₀" => Pieces.curve P j x
local notation "W₀" i => Relative.Cover.weight (U) i i


variable {k₀ : DetFrames P}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x}
    {W : NormalWindow k₀ j} (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)

include hW in
theorem window_energy (B₀ : ℝ) (J : FrameGauge S R hx M.p M.point M.projects he hY hZ m)
    (ht : S.Isolates (windowSites hw)) :
    let q := W.solution x hw
    ∃ (L₁ : Labels S q.norm.data.cubic) (L₂ : Labels S q.norm.data.quad)
      (L₃ : Labels S q.H) (L₄ : Labels S q.I)
      (J₁ : Tracks L₁ x (J.coefficient (main M.seed.terms).cubic))
      (J₂ : Tracks L₂ x (J.coefficient (main M.seed.terms).quad))
      (J₃ : Tracks L₃ x (J.coefficient (other M.seed.terms).cubic))
      (J₄ : Tracks L₄ x (J.coefficient (other M.seed.terms).quad)),
    ∃ T T' : ℝ, 0 < T ∧ 0 < T' ∧ ∀ r : ℝ, 0 < r → r < T → r < T' →
    ∃ (A : Relative.Curvature (U)) (f t₁ : Relative.Field (U)) (φ : ℝ → ℝ)
      (g₁ : Fin S.size → Model d × ℂ → ℝ),
      S.Framed R hx he hY hZ m A ∧ (U).Separate f A t₁ ∧ Retains φ B₀ ∧
      (∀ i, ContDiff ℝ ∞ (g₁ i)) ∧
      (∀ y i, A.vertical y i = dd (restrict y (g₁ i))) ∧
      ∀ᶠ y in 𝓝 x, ∃ (K₁ : Plane.Cover (Fin S.size)) (v w : Plane.Field K₁),
        (∀ i j, K₁.weight i j = restrict y ((U).weight i j)) ∧
        (∀ i z, 0 ≤ K₁.weight i i z) ∧
        (Display.full f A t₁).potential y =
          (K₁.tests.energy (A.continuous y)).height w.asTest v.asTest ∧
        Shaped J₁ J₂ y r T (fun i => K₁.weight i i) (fun i => restrict y (g₁ i)) v.val ∧
        Shaped J₃ J₄ y r T' (fun i => K₁.weight i i) (fun i => restrict y (g₁ i)) w.val := by
  let _ := M.open_map
  obtain ⟨⟨L₁,⟨J₁⟩⟩,⟨L₂,⟨J₂⟩⟩,⟨L₃,⟨J₃⟩⟩,⟨L₄,⟨J₄⟩⟩⟩ :=
    window_tracks hW hw M.projects J ht
  let q := W.solution x hw
  refine ⟨L₁,L₂,L₃,L₄,J₁,J₂,J₃,J₄,
    J.shaped_energy B₀ (k₀ j) M.high M.seed J₁ J₂ J₃ J₄ q.norm.apart q.apart ?_ ?_ ?_ ?_⟩
  · exact fun i b hb hu => ht i b hb (Or.inl (Or.inl (Or.inl (Or.inl hu))))
  · exact fun i b hb hu => ht i b hb (Or.inl (Or.inl (Or.inl (Or.inr hu))))
  · exact fun i b hb hu => ht i b hb (Or.inl (Or.inl (Or.inr hu)))
  · exact fun i b hb hu => ht i b hb (Or.inl (Or.inr hu))

end FrameGauge
end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
