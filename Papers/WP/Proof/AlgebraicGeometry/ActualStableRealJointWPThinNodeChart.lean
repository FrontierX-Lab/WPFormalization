import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeSingular

/-! Local node charts through the chosen point and nonvanishing on neighboring smooth fibres. -/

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

theorem node_chart [IsLocallyNoetherian S] (r : W ⟶ F.prestable.curve) [IsOpenImmersion r]
    (x : Point W) (hn : r (x o) ∉ (p).smoothLocus) :
    ∃ (B : CommRingCat.{0}) (t : Point (Spec B)) (q : Spec B ⟶ W), Etale q ∧
      t ≫ q = x ∧ Nonempty (ActualRelativeStandardNodeChart (p) (q ≫ r)) := by
  obtain ⟨Z,j,z,hz,hj,h⟩ :=
    actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase (p)
      (fun K _ b => (F.prestable.geometricFibres K b).nodal) (r (x o))
  rcases h with ⟨_,hd⟩ | hC
  · apply False.elim
    apply hn
    rw [← hz]
    exact actual_mem_smoothLocus_of_etale_relativeOne (p) j z
  obtain ⟨C⟩ := hC
  obtain ⟨m,hm,_⟩ := actualEtale_lift_algebraicallyClosedPoint j (x ≫ r) z hz
  obtain ⟨B,t,k,q,hk,hq,_,ht,he⟩ := restrict_etale r x j m hm
  exact ⟨B,t,q,hq,ht,⟨{
    coeff := C.coeff
    smoothing := C.smoothing
    v := C.v
    n := k ≫ C.n
    projection_eq := by rw [← he,Category.assoc,C.projection_eq,Category.assoc]
  }⟩⟩

variable [IsAffine S] {j : Z ⟶ F.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart F.prestable.projection j)

omit [IsAffine S] [Etale j] in
theorem coordinates_product (m : Point Z) :
    pull (m ≫ C.n) (first C.smoothing) * pull (m ≫ C.n) (second C.smoothing) =
      pull (Smoothing.special C m) C.smoothing := by
  unfold Smoothing.special
  rw [← Category.assoc m C.n]
  conv_rhs => rw [pull,Spec.preimage_comp,relativeAffineNodeProjection,Spec.preimage_map]
  rw [← map_mul,show first C.smoothing * second C.smoothing = _ from coordinate_relation _ _]
  rfl

theorem excludes_origin (m w : Point Z) (hw : Smoothing.special C w = Smoothing.special C m)
    (hs : Smooth (pullback.snd p (m ≫ j ≫ p)))
    (hx : pull (w ≫ C.n) (first C.smoothing) = 0)
    (hy : pull (w ≫ C.n) (second C.smoothing) = 0) : False := by
  have h : (w ≫ j) ≫ p = m ≫ j ≫ p := by
    have he' := congrArg (fun z : Point (Spec (CommRingCat.of C.coeff)) => z ≫ C.v) hw
    rw [Category.assoc,C.projection_eq]
    simpa only [Smoothing.special,Category.assoc] using he'
  have hh := Smoothing.fibre_smooth F (m ≫ j ≫ p) hs (w ≫ j) h
  rw [Scheme.Hom.comp_apply] at hh
  exact node_singular F C w hx hy hh

theorem nonsplit (m : Point Z) (hx : pull (m ≫ C.n) (first C.smoothing) = 0)
    (hy : pull (m ≫ C.n) (second C.smoothing) = 0) :
    ∃ r : C.coeff, pull (Smoothing.special C m) r ≠ 0 ∧
      ∀ u : Point Z, pull (Smoothing.special C u) r ≠ 0 → Smooth (pullback.snd p (u ≫ j ≫ p)) →
        pull (u ≫ C.n) (first C.smoothing) ≠ 0 ∧ pull (u ≫ C.n) (second C.smoothing) ≠ 0 := by
  obtain ⟨r,hr,hr'⟩ := Smoothing.persists C.smoothing C.n m hx hy
  refine ⟨r,hr,?_⟩
  intro u hu hs
  rw [← not_or,← mul_eq_zero,coordinates_product F C u]
  intro ha
  obtain ⟨w,hw,h₁,h₂⟩ := hr' _ hu ha
  exact excludes_origin F C u w hw hs h₁ h₂

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
