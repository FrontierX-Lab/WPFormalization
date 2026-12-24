import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceComplete

/-! The actual moving weights give complete slice partitions near the chosen base point. -/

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

local notation "M" => motion S R hx he hY hZ

def diagonalWeight (y : Model d) (i : Fin S.size) (z : ℂ) := (M).weight i i (y, z)

local notation "w" => diagonalWeight S R hx he hY hZ

theorem complete_slices : ∀ᶠ y in 𝓝 x, ∀ h : S.RegularSlice R hx he hY hZ y,
    h.Complete ((w) y) := by
  filter_upwards [S.fibre_partition R hx he hY hZ,S.slice_inner R hx he hY hZ]
    with y hμ hi
  obtain ⟨μ,h₁,h₂,h₃⟩ := hμ
  intro h
  constructor
  · intro i
    have hc : Continuous (fun z : ℂ => (y, z)) := continuous_const.prodMk continuous_id
    have hs : tsupport ((w) y i) ⊆ (fun z => (y, z)) ⁻¹' tsupport ((M).weight i i) :=
      closure_minimal (fun _ hz => subset_tsupport _ hz) ((isClosed_tsupport _).preimage hc)
    exact fun z hz => hi i z (hs hz)
  intro t ht
  rw [← h₁ t ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hn : μ t.val i = 0
  · rw [hn]
    by_contra hv
    obtain ⟨z,hz,heq,hp⟩ := (h.disk i).visible_in hv
    have hr : (y, z) ∈ tsupport ((M).weight i i) := subset_tsupport _ hp
    rw [heq] at hn
    exact hp ((h₂ i z hr i).symm.trans hn)
  obtain ⟨z,hz,heq,hp⟩ := h₃ _ i hn
  have he' : t.val = (h.disk i).point z := heq.symm
  rw [he', (h.disk i).visible_at _ hz]
  rw [← he']
  exact hp

theorem complete_centre :
    (S.regular_centre R hx he hY hZ).Complete ((w) x) :=
  (S.complete_slices R hx he hY hZ).self_of_nhds _

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
