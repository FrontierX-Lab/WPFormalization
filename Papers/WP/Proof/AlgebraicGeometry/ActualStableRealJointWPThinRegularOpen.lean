import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeModel

/-! A smooth point admits an open chart of relative dimension one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

variable [IsAffine S]

theorem branch_lift {j : Z ⟶ F.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart F.prestable.projection j) (m : Point Z)
    (hs : j (m o) ∈ (p).smoothLocus) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ F.prestable.curve) (t : Y), q t = j (m o) ∧ Etale q ∧
      SmoothOfRelativeDimension 1 (q ≫ p) := by
  have hh : ∃ b : Bool, pull (m ≫ C.n) (branchCoordinate C.smoothing b) ≠ 0 := by
    by_contra! h
    exact node_singular F C m (h false) (h true) hs
  obtain ⟨b,hn⟩ := hh
  let a := C.smoothing
  let N := NodeTensor.CoordinateRing C.coeff a
  let u := Spec.algebraMap N (BranchLocalization a b)
  let q := relativeAffineNodeProjection a
  let _ : IsOpenImmersion u := IsOpenImmersion.of_isLocalization (branchCoordinate a b)
  have hy : C.n (m o) ∈ Set.range u := by
    let c : N := branchCoordinate a b
    have hR : Set.range u = (↑(PrimeSpectrum.basicOpen c) : Set (PrimeSpectrum N)) :=
      PrimeSpectrum.localization_away_comap_range (BranchLocalization a b) c
    rw [hR,← Scheme.Hom.comp_apply]
    exact (mem_basic _ _).mpr hn
  obtain ⟨z,hz⟩ := hy
  obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := C.n) (g := u) (m o) z hz.symm
  let v := pullback.fst C.n u ≫ j
  let _ : SmoothOfRelativeDimension 1 (u ≫ q) :=
    actualUniversalNodeBranchProjection_smooth C.coeff a b
  let _ : SmoothOfRelativeDimension 0 (pullback.snd C.n u) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  let _ : SmoothOfRelativeDimension 0 C.v :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  refine ⟨_,v,t,congrArg j ht,inferInstance,?_⟩
  have he : v ≫ p = (pullback.snd C.n u ≫ (u ≫ q)) ≫ C.v := by
    rw [Category.assoc,C.projection_eq,pullback.condition_assoc,Category.assoc,Category.assoc]
  rw [he]
  exact inferInstanceAs (SmoothOfRelativeDimension ((0 + 1) + 0) _)

theorem smooth_lift [IsLocallyNoetherian S] (x : Point F.prestable.curve)
    (hs : x o ∈ (p).smoothLocus) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ F.prestable.curve) (t : Y), q t = x o ∧
      IsOpenImmersion q ∧ SmoothOfRelativeDimension 1 (q ≫ p) := by
  obtain ⟨Z,j,z,hz,hj,h⟩ :=
    actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase (p)
      (fun K _ b => (F.prestable.geometricFibres K b).nodal) (x o)
  rcases h with ⟨ho,hd⟩ | hc
  · exact ⟨Z,j,z,hz,ho,hd⟩
  obtain ⟨C⟩ := hc
  obtain ⟨m,_,hm⟩ := actualEtale_lift_algebraicallyClosedPoint j x z hz
  obtain ⟨Y,q,t,ht,hq,hq'⟩ := branch_lift F C m (by rwa [hm,hz])
  let _ : IsNoetherianRing Γ(S, ⊤) := IsLocallyNoetherian.component_noetherian
    ⟨⊤,isAffineOpen_top S⟩
  let _ : SmoothOfRelativeDimension 1 (q ≫ p ≫ S.isoSpec.hom) := by
    rw [← Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) _)
  obtain ⟨U,i,hi,⟨u,hu⟩,h'⟩ :=
    actualAffineGroundSmoothOpen_of_etaleLift (F.prestable.projection ≫ S.isoSpec.hom) q t
  refine ⟨U,i,u,?_,hi,?_⟩
  · rw [hu,ht,hm,hz]
  have h₀ : (i ≫ p ≫ S.isoSpec.hom) ≫ S.isoSpec.inv = i ≫ p := by simp
  rw [← h₀]
  exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) _)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
