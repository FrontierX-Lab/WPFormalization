import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLineImage
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLocalPair

/-! Analytic affine line parameters avoid the closed marked sections near ordinary points. -/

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

open Metric
variable {R : Type} [CommRing R]
open WP.Geometry WP.AlgebraicGeometry.CurveGenus

theorem graph_analytic (t : Point (Spec (CommRingCat.of R))) (c z : ℂ) :
    AnalyticPoints (fun w : ℂ => graph t (w + c)) z := by
  filter_upwards with y r
  obtain ⟨r,rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) R))).inv).surjective r
  have he : (fun i => pull (graph t (i + c)) r) = fun i =>
      complexPointEval (graph t (i + c))
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) R))).inv r) :=
    funext fun i => Smoothing.element _ r
  rw [← he]
  clear he
  simp only [graph,pull,sp,Spec.preimage_map,CommRingCat.hom_ofHom]
  induction r using MvPolynomial.induction_on with
  | C b =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact analyticAt_const
  | add f q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X f i hp =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X']
    exact hp.mul (analyticAt_id.add analyticAt_const)

theorem avoid_section [IsAffine Z] (j : Z ⟶ F.prestable.curve) (m : Point Z)
    [IsClosedImmersion (m ≫ j ≫ p)] (ho : ∀ i, m ≫ j ≠ (m ≫ j ≫ p) ≫ F.prestable.marks i) :
    ∀ᶠ u in around m, ∀ i, u ≫ j ≠ (u ≫ j ≫ p) ≫ F.prestable.marks i := by
  rw [eventually_all]
  intro i
  apply avoid_mark F j m i
  intro h
  let _ : IsClosedImmersion (F.prestable.marks i) :=
    stableMarked_section_isClosedImmersion F i
  let _ : IsClosedImmersion ((m ≫ j) ≫ p) := by rw [Category.assoc]; infer_instance
  let _ := IsClosedImmersion.of_comp (m ≫ j) (p)
  have hs : Set.range (m ≫ j) ⊆ Set.range (F.prestable.marks i) := by
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w (IsLocalRing.closedPoint ℂ)]
    exact h
  obtain ⟨b,hb⟩ := reducedClosedImmersion_exists_lift_of_range_subset (m ≫ j) _ hs
  apply ho i
  rw [← Category.assoc,← hb,Category.assoc b,F.prestable.section_eq,Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
