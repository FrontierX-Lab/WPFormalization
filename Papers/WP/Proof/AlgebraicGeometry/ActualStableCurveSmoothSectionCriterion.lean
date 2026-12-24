import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveWithSmoothMark
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRetainPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalPreservesStableFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedSmoothSection

/-! The unchanged families correspond to the smooth sections on the universal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)

variable {g : ℕ}

private abbrev N (X : StableCurveWithSection S g) :=
  SmoothSectionNeighbourhood X.family.family.prestable.projection X.point

/-- A smooth neighbourhood at the given section passes each field test. -/
theorem StableCurveWithSection.smoothAtFieldTest (X : StableCurveWithSection S g) (H : N X)
    {K : Type} [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ X.family.base) :
    actualSectionSmoothAtFieldTest X.family.family.prestable.projection X.point y := by
  intro w hw he
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y
    (X.family.ground ≫ Spec.algebraMap ℚ ℂ)
  let B := (X.markSmooth H).family
  let A := cartesianStableFamily B y
  let _ : IsProper A.prestable.projection := A.prestable.proper
  let x := A.prestable.marks 0 (IsLocalRing.closedPoint K)
  let D : IrreducibleComponent A.prestable.curve :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hx : x ∈ D.val := mem_irreducibleComponent
  have eq : w = A.prestable.marks 0 := by
    apply pullback.hom_ext
    · exact hw.trans
        (cartesianMarks_fst B.prestable.projection y B.prestable.marks
          B.prestable.section_eq 0).symm
    · exact he.trans
        (cartesianMarks_snd B.prestable.projection y B.prestable.marks
          B.prestable.section_eq 0).symm
  rw [eq]
  exact (actualStableFieldMark_lift_on_normalizedComponent A 0 D hx).2

namespace StableMarkedFamilyOver

private abbrev M (g : ℕ) := StableMarkedFamilyOver S g 1

variable (h : 2 < 2 * g) (F : M g)

private abbrev c := (forgetContraction h).app F
private abbrev V := (retainPoint h).obj F

set_option maxRecDepth 6400 in
set_option maxHeartbeats 5600000 in
-- Both directions use the actual image of the original marking.
/-- A neighbourhood smooth over the entire test base exists exactly when the
original contraction is invertible. -/
theorem retainPoint_smooth_iff_isIso : Nonempty (N (V h F)) ↔ IsIso (c h F) := by
  constructor
  · rintro ⟨H⟩
    apply actualForgetOnlyMarkCanonicalGlued_isIso_of_unmarkedStable F.ground F.family h
    intro K _ _ y
    exact actualForgetOnlyMarkContractedSection_finite_of_smooth F.ground F.family h y
      ((V h F).smoothAtFieldTest H y)
  · intro hc
    let W := F.family.prestable.smoothMarks 0
    let _ : IsOpenImmersion W.j := W.open_j
    have ho : c h F ≫ (V h F).family.family.prestable.projection = F.family.prestable.projection :=
      actualForgetOnlyMarkCanonicalAffineGluedComparison_over F.ground F.family h
    exact ⟨{
      U := W.U
      j := W.j ≫ c h F
      open_j := inferInstance
      sectionLift := W.sectionLift
      factor := by rw [← Category.assoc, W.factor]; rfl
      smooth := by rw [Category.assoc, ho]; exact W.smooth }⟩

/-- Every map between the smooth images has a unique lift to the original
marked families with its prescribed base and total-space square. -/
theorem retainPoint_bijective_on_smooth (G : M g) (hF : N (V h F)) (hG : N (V h G)) :
    Function.Bijective (fun a : F ⟶ G => (retainPoint h).map a) :=
  retainPoint_bijective h ((retainPoint_smooth_iff_isIso h F).mp ⟨hF⟩)
    ((retainPoint_smooth_iff_isIso h G).mp ⟨hG⟩)

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
