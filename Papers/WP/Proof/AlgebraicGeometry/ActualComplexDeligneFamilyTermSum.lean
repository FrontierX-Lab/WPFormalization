import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTerm

/-! Smoothness and supported weights of the sum of finitely many regular terms. -/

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

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

namespace FamilyTerm

variable {α : Type} (B : α → FamilyTerm P j)
    (f : α → Point (P.family j).family.prestable.curve → ℝ)
    (hf : ∀ i, FamilyBump.SmoothOnGerms P j (f i))

def raw : Relative.Regular α (Model d) where
  wt i := (B i).cutoff (f i)
  first i := (B i).first
  second i := (B i).second
  curvature i := (B i).omega
  cutoff i := (B i).cutoff_test (f i) (hf i)
  fst i := (B i).hf
  snd i := (B i).hs
  curv i := (B i).ho

def weighted : Relative.Regular α (Model d) :=
  {raw B f hf with
    wt := fun i => (B i).cutoff (f i) * (B i).weight
    cutoff := fun i => ((B i).cutoff_test (f i) (hf i)).mul_right (B i).hw}

variable (y : Model d)
local notation "L" => Density.Slice.regular (raw B f hf) y

theorem inner_support (i : α) :
    tsupport ((L).cover.wt i) ⊆ ball (0 : ℂ) (B i).pad.rIn :=
  (B i).cutoff_inner y (f i)

variable [Fintype α]

theorem weighted_height :
    (weighted B f hf).height y =
      (L).cover.integral (fun i z => (B i).weight (y, z) * (L).value i z) := by
  rw [← Density.Slice.regular_height, Density.Slice.height]
  unfold Partition.integral
  apply Finset.sum_congr rfl
  intro i _
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  change ((B i).cutoff (f i) (y, z) * (B i).weight (y, z)) * (L).value i z =
    (B i).cutoff (f i) (y, z) * _
  rw [mul_assoc]

theorem partition (h : ∀ i, (B i).Valid y)
    (t : Place) (ht : t ≫ pr = (coords).point y) (hy : y ∈ (coords).domain)
    (hs : ∑ i, (B i).bump.ext t * f i t = 1) :
    ∑ i, (h i).disk.visible ((L).cover.wt i) t = 1 := by
  rw [← hs]
  exact Finset.sum_congr rfl fun i _ => (h i).visible (f i) t ht hy

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
