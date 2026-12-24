import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyJointCentre
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularKept
import Papers.WP.Proof.AlgebraicGeometry.StableFamilyBaseChangeCoherence

/-! Limits of analytic disks on stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

variable (C : StableMarkedCurveFamily Y g (n + 1))
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks

open Clutch.Contract Forget Forget.Fibre
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

variable (q : Y ⟶ k₀)
    {u : I → Point Y} {v : Point Y} {D : I → ℂ → Point C.prestable.curve}
local notation "p₀" => (π₀) ≫ q
local notation "K₀" => closedBall (0 : ℂ) 1


include q in
theorem after_open [IsLocallyNoetherian Y] (hr : 2 < 2 * g + n) (hv : Keeps C.prestable (v (o))) :
    ∃ (S : Scheme.{0}) (_ : IsAffine S) (j : S ⟶ Y) (_ : IsOpenImmersion j)
      (w : Point S), w ≫ j = v ∧
        SelectedChart.StaysStable Submersion.keep (cartesianStableFamily C j) := by
  let U : Y.Opens := ⟨{y | Keeps C.prestable y},keeps_open q C hr⟩
  obtain ⟨V,hV,hv',hs⟩ := exists_isAffineOpen_mem_and_subset (x := v (o)) (U := U) hv
  obtain ⟨w,hw⟩ := lift_affine_open (s := v) hV hv'
  refine ⟨_,inferInstance,hV.fromSpec,inferInstance,w,hw,?_⟩
  intro K _ _ y
  apply (SelectedChart.at_pullback_iff Submersion.keep C _ y).mpr
  have h' : hV.fromSpec (y (IsLocalRing.closedPoint K)) ∈ (V : Set Y) := by
    rw [← hV.range_fromSpec]
    exact Set.mem_range_self _
  exact (show Keeps C.prestable _ from hs h') K (y ≫ hV.fromSpec) rfl

variable {S : Scheme.{0}} (j : S ⟶ Y)
    (h : SelectedChart.StaysStable Submersion.keep (cartesianStableFamily C j))

def after (h : SelectedChart.StaysStable Submersion.keep (cartesianStableFamily C j)) :
    StableMarkedCurveFamily S g n where
  prestable := actualPrestableSelectedMarks Submersion.keep (cartesianStableFamily C j)
  stable := h

theorem after_smooth (p : Point S)
    (hs : Smooth (cartesianStableFamily C (p ≫ j)).prestable.projection) :
    Smooth (pullback.snd (after C j h).prestable.projection p) := by
  let e := (cartesianStableFamilyComposition j p).app C
  let a : cartesianStableFamily (cartesianStableFamily C j) p ⟶
      cartesianStableFamily C (p ≫ j) := e.hom
  have ht : Smooth (cartesianStableFamily (cartesianStableFamily C j) p).prestable.projection := by
    rw [← a.hom_over]
    infer_instance
  exact ht

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
