import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodePoints
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodeSmoothBranches

/-! A singular point in a relative node chart lies above the parameter's zero locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open SmoothingDensity Filter
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ
variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat finite_bad

variable {Z : Scheme.{0}} {j : Z ⟶ F.prestable.curve} [Etale j]
  (C : ActualRelativeStandardNodeChart F.prestable.projection j)

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

variable [IsLocallyNoetherian S]

theorem branch_zero (m : k ⟶ Z) (h : j (m o) ∉ (p).smoothLocus) (b : Bool) :
    pull (m ≫ C.n) (branchCoordinate C.smoothing b) = 0 := by
  by_contra hn
  let a := C.smoothing
  let N := NodeTensor.CoordinateRing C.coeff a
  let u := Spec.algebraMap N (BranchLocalization a b)
  let q := relativeAffineNodeProjection a
  let _ : IsOpenImmersion u := IsOpenImmersion.of_isLocalization (branchCoordinate a b)
  have hy : C.n (m o) ∈ Set.range u := by
    let c : N := branchCoordinate a b
    have hR : Set.range u = (↑(PrimeSpectrum.basicOpen c) : Set (PrimeSpectrum N)) :=
      PrimeSpectrum.localization_away_comap_range (BranchLocalization a b) c
    rw [hR,← Scheme.Hom.comp_apply,← Spec.map_preimage (m ≫ C.n)]
    apply (PrimeSpectrum.mem_basicOpen _ _).mpr
    change pull (m ≫ C.n) c ∉ IsLocalRing.maximalIdeal ℂ
    simpa [IsLocalRing.maximalIdeal_eq_bot] using hn
  obtain ⟨z,hz⟩ := hy
  obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := C.n) (g := u) (m o) z hz.symm
  let v := pullback.fst C.n u ≫ j
  let _ : Etale v := inferInstanceAs (Etale (pullback.fst C.n u ≫ j))
  let _ : SmoothOfRelativeDimension 1 (u ≫ q) :=
    actualUniversalNodeBranchProjection_smooth C.coeff a b
  let _ : SmoothOfRelativeDimension 0 (pullback.snd C.n u) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  let _ : SmoothOfRelativeDimension 0 C.v :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  let _ : SmoothOfRelativeDimension 1 (v ≫ p) := by
    have he : v ≫ p = (pullback.snd C.n u ≫ (u ≫ q)) ≫ C.v := by
      rw [Category.assoc,C.projection_eq,pullback.condition_assoc,Category.assoc,Category.assoc]
    rw [he]
    exact inferInstanceAs (SmoothOfRelativeDimension ((0 + 1) + 0) _)
  have hm := actual_mem_smoothLocus_of_etale_relativeOne (p) v t
  apply h
  change (pullback.fst C.n u ≫ j) t ∈ (p).smoothLocus at hm
  rwa [Scheme.Hom.comp_apply,ht] at hm

theorem chart_zero (m : k ⟶ Z) (h : j (m o) ∉ (p).smoothLocus) :
    pull (special C m) C.smoothing = 0 := by
  have hx : pull (m ≫ C.n) (first C.smoothing) = 0 := branch_zero F C m h false
  rw [special,pull,← Category.assoc,Spec.preimage_comp,relativeAffineNodeProjection,
    Spec.preimage_map]
  change pull (m ≫ C.n) (algebraMap _ _ _) = _
  rw [← coordinate_relation,map_mul]
  exact mul_eq_zero_of_left hx _


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
