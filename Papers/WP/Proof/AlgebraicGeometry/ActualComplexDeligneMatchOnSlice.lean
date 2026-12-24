import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceReadWeight

/-! Assemble the analytic change of variables for moving fibre integrals. -/

noncomputable section
set_option autoImplicit false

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

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

variable {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "K" i => Patch.recover (S.patch i) R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

namespace RegularSlice

variable {S R hx he hY hZ} {y : Model d} (h : S.RegularSlice R hx he hY hZ y)

variable {x' : Model d} [Smooth (P.curve j x').prestable.projection]
    {T : System F (P.curve j x')} {hx' : x' ∈ (P j).coordinates.domain}
    (h' : T.RegularSlice R hx' he hY hZ y)
    (i : Fin S.size) (l : Fin T.size)

local notation "δ" a:max b:max =>
  FamilySlice.change (RegularSlice.disk h a) (RegularSlice.disk h' b)

def matchOnSlice (L : Density.Slice (Fin S.size)) (U : Density.Slice (Fin T.size))
    (hl : h.Complete L.cover.wt) (hu : h'.Complete U.cover.wt)
    (comp : ∀ i l z, z ∈ (δ i l).source →
      L.first i z = U.first l ((δ i l) z) ∧
      L.second i z = U.second l ((δ i l) z) ∧
      L.omega i z = |(fderiv ℝ (δ i l) z).det| * U.omega l ((δ i l) z)) :
    Density.Match L U where
  disk i l := {
    change := δ i l
    holomorphic := fun _ hz => ((h.disk i).holomorphic (h'.disk l) hz).1.differentiableAt
    left := h.readWeight h' i l (U.cover.wt l)
    right := h'.readWeight h l i (L.cover.wt i)
    cl := h.readWeight_cont h' i l (U.cover.continuous l) (U.cover.compact l) (hu.1 l)
    cr := h'.readWeight_cont h l i (L.cover.continuous i) (L.cover.compact i) (hl.1 i)
    from_left := fun _ hw ht => h.readWeight_mem h' i l (hl.1 i (subset_tsupport _ hw)) ht
    from_right := fun _ hw ht => h'.readWeight_mem h l i (hu.1 l (subset_tsupport _ hw)) ht
    read := fun _ hz => h.readWeight_change h' i l _ _ hz
    scalar := by
      intro z hw ht
      have heq := comp i l z (h.readWeight_mem h' i l (hl.1 i (subset_tsupport _ hw)) ht)
      exact ⟨heq.1,heq.2.1⟩
    form := fun z hw ht =>
      (comp i l z (h.readWeight_mem h' i l (hl.1 i (subset_tsupport _ hw)) ht)).2.2 }
  source i z hw _ := h.readWeight_sum h' i hu (hl.1 i (subset_tsupport _ hw))
  target l z hw _ := h'.readWeight_sum h l hl (hu.1 l (subset_tsupport _ hw))

end RegularSlice

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
