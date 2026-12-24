import Papers.WP.Proof.Geometry.RelativeProjectiveLineMarkedComplements
import Papers.WP.Proof.Geometry.ActualConicComponentSpecialPoints
import Papers.WP.Proof.AlgebraicGeometry.NodalConicLaurentOverlapCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedPrestableModel

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace Exceptional

variable (K : Type) [Field K]

theorem line_zero : Set.range (projectiveOrigin K) =
    (Set.range (ProjectiveLineInfinity.embedding K))ᶜ := by
  rw [← affineZero_eq_origin]
  ext z
  constructor
  · rintro ⟨x,rfl⟩ h
    change affinePoint K 0 x ∈ (linePolynomialChart K true).opensRange at h
    rw [linePolynomialChart_infinity_range] at h
    change x ∈ affinePoint K 0 ⁻¹ᵁ infinityOpen K at h
    rw [affinePoint_preimage_infinityOpen, PrimeSpectrum.basicOpen_zero] at h
    exact h
  intro h
  obtain ⟨b,y,rfl⟩ := (lineTwoChartCover K).exists_eq z
  change Bool at b
  cases b
  · have he : y ∉ lineChartEmbedding K ⁻¹ᵁ infinityOpen K := by
      rw [← linePolynomialChart_infinity_range]
      exact h
    rw [lineChart_preimage_infinityOpen] at he
    have hy : X ∈ y.asIdeal := not_not.mp he
    obtain ⟨w,hw⟩ := (value_zero_iff y).mp hy
    have hv : value (0 : K) =
        Spec.map (CommRingCat.ofHom (Polynomial.aeval 0 : K[X] →ₐ[K] K).toRingHom) := by
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · exact Polynomial.eval_C.trans (Polynomial.aeval_C 0 c).symm
      exact Polynomial.eval_X.trans (Polynomial.aeval_X 0).symm
    rw [hv] at hw
    exact ⟨w,congrArg (lineChartEmbedding K) hw⟩
  exact (h ⟨y,rfl⟩).elim

theorem branch_complement (b : Bool) :
    (Set.range (ProjectiveZeroFiber.specialInfinityEmbedding K b))ᶜ =
      Set.range (componentMorphism K (!b)) := by
  rw [← infinityEmbedding_component]
  have hi : IsPullback (projectiveOrigin K) (projectiveOrigin K)
      (componentMorphism K b) (componentMorphism K (!b)) := by
    cases b
    · exact global_isPullback K
    exact (global_isPullback K).flip
  have hc : Set.range (componentMorphism K b) ∪ Set.range (componentMorphism K (!b)) =
      Set.univ := by
    cases b
    · exact componentMorphism_cover K
    rw [Set.union_comm]
    exact componentMorphism_cover K
  ext x
  constructor
  · intro h
    rcases (show x ∈ Set.range (componentMorphism K b) ∪
        Set.range (componentMorphism K (!b)) by rw [hc]; trivial) with ⟨z,rfl⟩ | hz
    · have he : z ∈ Set.range (projectiveOrigin K) := by
        rw [line_zero]
        rintro ⟨y,rfl⟩
        exact h ⟨y,rfl⟩
      exact (ConicContraction.range_iff hi z).mp he
    exact hz
  intro h
  rintro ⟨z,rfl⟩
  have he := (ConicContraction.range_iff hi (ProjectiveLineInfinity.embedding K z)).mpr h
  rw [line_zero] at he
  exact he ⟨z,rfl⟩

end Exceptional

end WP.AlgebraicGeometry.MarkedCurves.SepTree
