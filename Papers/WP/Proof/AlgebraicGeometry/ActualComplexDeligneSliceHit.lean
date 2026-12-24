import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyMatch

/-! Every contributing point of a new disk comes from a contributing old disk. -/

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

variable (hy : y ∈ (P j).coordinates.domain)
    [Smooth (P.curve j y).prestable.projection] (T : System F (P.curve j y))
    (i : Fin S.size) (r : Fin T.size)

local notation "D" => RegularSlice.disk h i
local notation "E" => RegularSlice.disk (regular_centre T R hy he hY hZ) r
local notation "pt" t => Disk.point (System.disk T r) t ≫
  pullback.fst pr (LocalChart.point (FramedChart.coordinates (P j)) y)

local notation "δ" => sliceChange h hy T i r

theorem hit (hc : h.Complete (S.diagonalWeight R hx he hY hZ y))
    {w : ℂ} (hw : (T.familyCover R hy he hY hZ).weight r r (y, w) ≠ 0) :
    ∃ i z, z ∈ (h.sliceChange hy T i r).source ∧ h.sliceChange hy T i r z = w ∧
      (S.familyCover R hx he hY hZ).weight i i (y, z) ≠ 0 := by
  have hr : w ∈ ball (0 : ℂ) (T.disk r).small.r :=
    (T.complete_centre R hy he hY hZ).1 r (subset_tsupport _ hw)
  have hu := hc.2 ⟨(E).point w,(T.regular_centre R hy he hY hZ).on_ground r hr⟩
    ((T.regular_centre R hy he hY hZ).ground r hr).1
  obtain ⟨i,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu.symm ▸ one_ne_zero)
  obtain ⟨z,hz,he,hn'⟩ := (h.disk i).visible_in hn
  have h₀ : z ∈ (h.sliceChange hy T i r).source := ⟨hz,w,hr,he.symm⟩
  exact ⟨i,z,h₀,(h.disk i).transfer_eq (E) hr he.symm,hn'⟩

end RegularSlice

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
