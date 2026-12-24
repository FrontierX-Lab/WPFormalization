import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermFields
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteFields

/-! A finite family of compatible terms covers the entire support of the excision. -/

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
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}

open MeasureTheory

namespace FamilyTerm

variable (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m) (φ : ℝ → ℝ)

local notation "J" T => regular_centre T R hx he hY hZ

open Passage
variable {φ}

include hx in
theorem exists_cover [CompactSpace Q.Orbits]
    {D : Symbol.Germ B (k₀ j) (P j).coordinates x}
    (hD : Evaluation.Realizes D W) (hw : x ∈ W.domain)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (h₀ : φ 0 = 0) :
    ∃ (α : Type) (_ : Fintype α) (L : α → FamilyTerm P j),
      (∀ l, Fits R he hY hZ m F E φ W x (L l)) ∧
      (∀ᶠ y in 𝓝 x, ∀ u ∈ E.support, Covered F j (fun i => (L i).bump) Finset.univ u y) := by
  classical
  let I := {L : FamilyTerm P j // Fits R he hY hZ m F E φ W x L}
  let G := fun l : I => l.val.bump
  have hh (u) (hu : u ∈ E.support) :
      ∃ s : Finset I, ∀ᶠ z : Q.Orbits × Model d in 𝓝 (u, x), Covered F j G s z.1 z.2 := by
    obtain ⟨⟨i, y, hy⟩, rfl⟩ := Q.orbit_surjective u
    apply cover_orbit F R i j G hy hx V
    intro w hB hc
    obtain ⟨f, H, r, a, b, _, h₁, h₂⟩ := route_fields F R i j hx he hY hZ m
      D hD hw hφ hk h₀ hy (E.support_regular i hy hu) hc hB
    obtain ⟨L, hL, h₃, h₄⟩ := of_fields R he hY hZ m F E φ W x i f H r a b h₂
    exact ⟨⟨L, hL⟩, (x, 0), h₁.symm.trans (congrFun h₃.symm _), h₄⟩
  obtain ⟨s, hs⟩ := cover_compact F j G E.support_compact hh
  refine ⟨↥s, inferInstance, fun l => l.val.val, fun l => l.val.property, ?_⟩
  filter_upwards [hs] with y h u hu i w ht he' a
  obtain ⟨l, hl, hq⟩ := h u hu i w ht he' a
  exact ⟨⟨l, hl⟩, Finset.mem_univ _, hq⟩

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
