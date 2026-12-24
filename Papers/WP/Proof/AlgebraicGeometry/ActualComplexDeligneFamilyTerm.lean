import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageCoverOrbit

/-! A smooth weighted integrand on one product neighbourhood of the regular locus. -/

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

structure FamilyTerm (P : Pieces Y d) (j : Index Y) where
  bump : FamilyBump P j
  pad : ContDiffBump (0 : ℂ)
  radius : ℝ
  larger : pad.rOut < radius
  inner : ∀ p ∈ tsupport bump.val, p.2 ∈ ball (0 : ℂ) pad.rIn
  weight : Model d × ℂ → ℝ
  first : Model d × ℂ → ℝ
  second : Model d × ℂ → ℝ
  omega : Model d × ℂ → ℝ
  hw : ContDiff ℝ ∞ weight
  hf : ContDiff ℝ ∞ first
  hs : ContDiff ℝ ∞ second
  ho : ContDiff ℝ ∞ omega

namespace FamilyTerm

variable (B : FamilyTerm P j) (y : Model d)

def Valid : Prop :=
  ∀ z ∈ ball (0 : ℂ) B.radius,
    FamilyGerm (P := P) (j := j) B.bump.chart B.bump.read (y, z)

variable {y B}

def Valid.disk (h : B.Valid y) : FamilySlice P j y where
  «H» := B.bump.chart
  inv := B.bump.read
  radius := B.pad.rIn
  germ z hz := h z (ball_subset_ball (B.pad.rIn_lt_rOut.trans B.larger).le hz)

def Valid.full (h : B.Valid y) : FamilySlice P j y where
  «H» := B.bump.chart
  inv := B.bump.read
  radius := B.radius
  germ := h

variable (B y) (f : Point (P.family j).family.prestable.curve → ℝ)

def cutoff : Total → ℝ := B.bump.val * (f ∘ B.bump.chart)

theorem cutoff_test (hf : FamilyBump.SmoothOnGerms P j f) : Test (B.cutoff f) :=
  ⟨B.bump.smooth_weight hf, B.bump.compact.mul_right⟩

theorem cutoff_inner :
    tsupport (restrict y (B.cutoff f)) ⊆ ball (0 : ℂ) B.pad.rIn := by
  have ht : Continuous (fun z : ℂ => (y, z)) := continuous_const.prodMk continuous_id
  apply Set.Subset.trans _ (show {z | (y, z) ∈ tsupport B.bump.val} ⊆ ball _ _ from
    fun z hz => B.inner _ hz)
  apply closure_minimal _ ((isClosed_tsupport _).preimage ht)
  intro z hz
  have hw : B.bump.val (y, z) * f (B.bump.chart (y, z)) ≠ 0 := hz
  exact subset_tsupport B.bump.val (left_ne_zero_of_mul hw)

variable {y B}

theorem Valid.visible (h : B.Valid y) (t : Place)
    (ht : t ≫ pr = (coords).point y) (hy : y ∈ (coords).domain) :
    h.disk.visible (restrict y (B.cutoff f)) t = B.bump.ext t * f t := by
  by_cases hc : ∃ z ∈ ball (0 : ℂ) h.disk.radius, t = h.disk.point z
  · obtain ⟨z, hz, rfl⟩ := hc
    have hb : B.bump.read (B.bump.chart (y, z)) = (y, z) :=
      (h.disk.germ z hz).2.1.eq_of_nhds
    rw [h.disk.visible_at _ hz]
    change B.bump.val (y, z) * f _ = B.bump.ext (B.bump.chart (y, z)) * _
    rw [FamilyBump.ext, hb, ite_eq_left rfl]
    rfl
  have he : B.bump.ext t = 0 := by
    by_contra hn
    obtain ⟨he, hv⟩ := B.bump.ext_in hn
    have hs := subset_tsupport _ hv
    obtain ⟨ha, hp⟩ := (B.bump.germ _ hs).1.self_of_nhds
    rw [he, ht] at hp
    have h₁ := (coords).injOn hy ha hp
    apply hc
    refine ⟨(B.bump.read t).2, B.inner _ hs, ?_⟩
    change t = B.bump.chart (y, _)
    rw [h₁]
    exact he.symm
  rw [he, zero_mul, FamilySlice.visible, ite_eq_right hc]

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
