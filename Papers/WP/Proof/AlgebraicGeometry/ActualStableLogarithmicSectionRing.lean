import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicLine
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjComparison
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! The actual graded section ring of the original stable marked
logarithmic line, read in the true local unit frames on that curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev X := F.prestable.curve
private abbrev M := actualStableCanonicalLogarithmicLine F

private def O (x : X F) : (X F).Opens :=
  Classical.choose (actualStableCanonicalLogarithmicLine_rankOneFrames F x)

private theorem memO (x : X F) : x ∈ O F x :=
  (Classical.choose_spec (actualStableCanonicalLogarithmicLine_rankOneFrames F x)).1

private def frames (x : X F) :
    (M F).over (O F x) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O F x)) :=
  actualOpenFrame_ofScheme (Classical.choice
    (Classical.choose_spec (actualStableCanonicalLogarithmicLine_rankOneFrames F x)).2)

private abbrev u (i j : X F) : Γ(X F, O F i ⊓ O F j) :=
  actualOpenFrameTransition (O F) (frames F) i j

private theorem isCover : iSup (O F) = ⊤ := by
  apply le_antisymm le_top
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, memO F x⟩

/-- Homogeneous degree n is the actual global section module in the
n-th powers of the original logarithmic transition units. -/
abbrev actualStableLogarithmicZariskiPowerSections (n : ℕ) : Type :=
  actualZariskiLinePowerSections (O F) (u F) n

/-- The section ring is the graded ring of the original logarithmic line
on the actual given stable marked curve. -/
def actualStableLogarithmicSectionRing : Type :=
  actualZariskiLineSectionRing (O F) (u F)

instance : CommRing (actualStableLogarithmicSectionRing F) :=
  inferInstanceAs (CommRing (actualZariskiLineSectionRing (O F) (u F)))

/-- Degree one is exactly the true global module of the original
logarithmic line, using its original unit frames to express sections. -/
def actualStableLogarithmicPowerSections_one :
    Γ(M F, (⊤ : (X F).Opens)) ≃ₗ[Γ(X F, ⊤)] actualStableLogarithmicZariskiPowerSections F 1 := by
  let e := actualRankOneCoordinatesIso (O F) (frames F) (isCover F)
  have hu : (fun i j => u F i j) = fun i j => u F i j ^ (1 : ℕ) :=
    funext fun i => funext fun j => (pow_one _).symm
  let h : actualZariskiGluedLine (O F) (u F) =
      actualZariskiGluedLine (O F) (fun i j => u F i j ^ (1 : ℕ)) :=
    congrArg (actualZariskiGluedLine (O F)) hu
  let E := e ≪≫ eqToIso h
  let e₀ : (M F).val.obj (op (⊤ : (X F).Opens)) ≅
      (actualZariskiGluedLine (O F) (fun i j => u F i j ^ (1 : ℕ))).val.obj (op ⊤) :=
    PresheafOfModules.evaluation (X F).ringCatSheaf.obj (op ⊤) |>.mapIso
      ((SheafOfModules.forget (X F).ringCatSheaf).mapIso E)
  exact e₀.toLinearEquiv

/-- The base acts on the true degree-zero structural sections through
the original structural map of the stable marked curve. -/
def actualStableLogarithmicSectionRing_baseMap : R →+* actualStableLogarithmicSectionRing F :=
  (actualZariskiLineSectionRing_structureMap (O F) (u F)).comp
    (F.prestable.projection.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

/-- The original ring of functions acts on the true section ring. -/
instance actualStableLogarithmicSectionRing_algebra :
    Algebra Γ(X F, ⊤) (actualStableLogarithmicSectionRing F) :=
  inferInstanceAs (Algebra Γ(X F, ⊤) (actualZariskiLineSectionRing (O F) (u F)))

/-- The original power section modules viewed inside the total ring. -/
abbrev actualStableLogarithmicSectionRing_grade (d : ℕ) :
    Submodule Γ(X F, ⊤) (actualStableLogarithmicSectionRing F) :=
  actualZariskiLineSectionRing_grade (O F) (u F) d

/-- The original power grading gives the actual stable section algebra. -/
instance actualStableLogarithmicSectionRing_gradedAlgebra :
    GradedAlgebra (actualStableLogarithmicSectionRing_grade F) :=
  inferInstanceAs (GradedAlgebra (actualZariskiLineSectionRing_grade (O F) (u F)))

/-- Each internal degree is the actual section module of that power
of the original logarithmic line. -/
def actualStableLogarithmicSectionRing_gradeEquiv (d : ℕ) :
    actualStableLogarithmicZariskiPowerSections F d ≃ₗ[Γ(X F, ⊤)]
      actualStableLogarithmicSectionRing_grade F d :=
  actualZariskiLineSectionRing_gradeEquiv (O F) (u F) d

/-- The relative projective spectrum of the powers of the original
logarithmic line, using the actual internal section grading. -/
def actualStableLogarithmicSectionProj : Scheme :=
  Proj (actualStableLogarithmicSectionRing_grade F)

/-- The relative projective spectrum lies over the original affine base
through the original structural morphism on global functions. -/
def actualStableLogarithmicSectionProj_toBase :
    actualStableLogarithmicSectionProj F ⟶ Spec (CommRingCat.of R) :=
  gradedProjToCoefficients (actualStableLogarithmicSectionRing_grade F) ≫
    Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ F.prestable.projection.appTop)

/-- The actual positive powers must supply some generator at every
point of the original stable marked curve. -/
def actualStableLogarithmicSectionProj_hasPositiveCover : Prop :=
  actualZariskiLineSectionProj_hasPositiveCover (O F) (u F)

/-- With positive generation, the original marked curve has its
canonical comparison to the Proj of its true logarithmic powers. -/
def actualStableLogarithmicSectionProj_fromCurve
    (hcover : actualStableLogarithmicSectionProj_hasPositiveCover F) :
    X F ⟶ actualStableLogarithmicSectionProj F :=
  actualZariskiLineSectionProj_comparison (O F) (u F)
    (fun i j => (actualOpenFrameTransition (O F) (frames F) i j).isUnit) hcover

/-- The projection of the original comparison equals the very same
stable marked family's structure morphism to its actual base. -/
theorem actualStableLogarithmicSectionProj_fromCurve_over
    (hcover : actualStableLogarithmicSectionProj_hasPositiveCover F) :
    actualStableLogarithmicSectionProj_fromCurve F hcover ≫
      actualStableLogarithmicSectionProj_toBase F = F.prestable.projection := by
  let p := F.prestable.projection
  change actualZariskiLineSectionProj_comparison (O F) (u F) _ hcover ≫
    gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F) (u F)) ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.appTop) = p
  rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over, Spec.map_comp,
    ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
