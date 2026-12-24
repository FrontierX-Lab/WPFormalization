import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneExcision

/-! Use the same cutoff on all smooth fibres approaching a singular fibre. -/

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

def Excised [Smooth (P.curve j x).prestable.projection]
    (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m)
    (hw : x ∈ W.domain) (b : ℝ) : Prop :=
  ∃ (T : System F (C₀)) (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
    T.Isolates (windowSites hw) ∧ T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
    b = ∑ i, ∫ z, (E.weight (T.patch i).i ((T.patch i).a z) * T.weight i i z) *
      ((Display.full g A f).slice x).value i z

theorem excised_norm [CompactSpace Q.Orbits]
    {V₀ : NormalWindows k₀} (h : AdaptedWindows V₀)
    (F : Projection (stableSystem hr) Q P)
    (hf : ∀ i y (hy : y ∈ (Q i).coordinates.domain),
      Q.orbit ⟨i, y, hy⟩ ∈ F.nodeLocus → ∀ᶠ w in 𝓝 y, F.FibreFlat m i w) :
    ∃ E : Passage.Excision F m,
      ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (P j).coordinates.domain)
        (_ : Smooth (P.curve j y).prestable.projection),
        ∃ (hw : y ∈ (V₀.patch j x hx).domain) (b : ℝ),
          Excised R hy he hY hZ m F E hw b ∧
          smoothNorm R hy he hY hZ m F h.geometric =
            Real.exp b / Complex.normSq ((V₀.patch j x hx).coeff y) := by
  obtain ⟨B,hB,D,hD,_⟩ := h j x hx
  obtain ⟨E,hE⟩ := Passage.excise F R m hf hx hD (V₀.contains j x hx)
  refine ⟨E,?_⟩
  filter_upwards [hE,(V₀.patch j x hx).isOpen.eventually_mem (V₀.contains j x hx)]
    with y hy hw hd hs
  obtain ⟨T,A,g,f,ht,ha,hsep,hr⟩ := outside_norm R hd he hY hZ m h.geometric hw
    (hD.geometric y hw) F E.K E.closed E.flat (hy hw)
  exact ⟨hw,_,⟨T,A,g,f,ht,ha,hsep,rfl⟩,hr E.weight E.outside⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
