import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermSum

/-! Comparing a total-space chart against one isolated disk in a smooth fibre. -/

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

variable {y : Model d}
    {T : System F (P.curve j y)} {R : P.Pairs} {hy : y ∈ (P j).coordinates.domain}
    {he : e = d + 1} {hY : chartAtlas Y} {hZ : chartAtlas Z}
    [Smooth (P.curve j y).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    (hT : T.RegularSlice R hy he hY hZ y)
    (U : Density.Slice (Fin T.size)) (ρ : Fin T.size → ℂ → ℝ)

local notation "D" l => RegularSlice.disk hT l

variable {B₀ : FamilyTerm P j} (h : B₀.Valid y)

def Valid.Matches : Prop :=
  ∀ l z, z ∈ (h.disk.change (D l)).source →
    let δ := h.disk.change (D l)
    B₀.first (y, z) = U.first l (δ z) ∧
      B₀.second (y, z) = U.second l (δ z) ∧
      B₀.omega (y, z) = |(fderiv ℝ δ z).det| * U.omega l (δ z) ∧
      B₀.weight (y, z) = ρ l (δ z)

variable (l : Fin T.size)

def Valid.left (w : ℂ → ℝ) := h.full.readAcross (D l) B₀.pad w
def Valid.right (w : ℂ → ℝ) := (hT.fullDisk l).readAcross h.disk (T.disk l).pad w

theorem Valid.left_eq (w : ℂ → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) B₀.pad.rIn) :
    h.left hT l w z = (D l).visible w (h.disk.point z) := by
  rw [Valid.left, FamilySlice.readAcross, B₀.pad.one_of_mem_closedBall
    (ball_subset_closedBall hz), one_mul]
  rfl

theorem Valid.right_eq (w : ℂ → ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (T.disk l).small.r) :
    h.right hT l w z = h.disk.visible w ((D l).point z) := by
  rw [Valid.right, FamilySlice.readAcross, (T.disk l).pad.one_of_mem_closedBall
    (ball_subset_closedBall hz), one_mul]
  rfl

local notation "δ" => FamilySlice.change (Valid.disk h) (D l)

theorem Valid.left_mem (w : ℂ → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) B₀.pad.rIn)
    (hw : h.left hT l w z ≠ 0) : z ∈ (δ).source := by
  rw [h.left_eq hT l w hz] at hw
  obtain ⟨t, ht, he, _⟩ := (D l).visible_in hw
  exact ⟨hz, t, ht, he⟩

theorem Valid.right_mem (w : ℂ → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (T.disk l).small.r)
    (hw : h.right hT l w z ≠ 0) : z ∈ (δ).target := by
  rw [h.right_eq hT l w hz] at hw
  obtain ⟨t, ht, he, _⟩ := h.disk.visible_in hw
  exact ⟨hz, t, ht, he⟩

theorem Valid.read (v w : ℂ → ℝ) {z : ℂ} (hz : z ∈ (δ).source) :
    h.left hT l w z = w ((δ) z) ∧ v z = h.right hT l v ((δ) z) := by
  obtain ⟨ht, heq⟩ := h.disk.moves (D l) hz
  rw [show (δ) z = h.disk.transfer (D l) z from rfl, h.left_eq hT l w hz.1,
    h.right_eq hT l v ht]
  exact ⟨by rw [heq, (D l).visible_at w ht], by rw [← heq, h.disk.visible_at v hz.1]⟩

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
