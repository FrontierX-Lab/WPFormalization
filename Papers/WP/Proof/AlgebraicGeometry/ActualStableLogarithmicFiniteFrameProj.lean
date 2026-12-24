import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFiniteFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjReconstruction

/-! Relative Proj reconstruction from the genuine finite affine frames
of the original stable logarithmic line. -/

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
private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev O (i : Fin (C F).size) : (X F).Opens := ((C F).opens i).val
private abbrev u (i j : Fin (C F).size) : Γ(X F, O F i ⊓ O F j) :=
  actualOpenFrameTransition (O F) (C F).frame i j

/-- The actual global sections of a power, evaluated in the finite
affine frames of the original logarithmic line. -/
abbrev actualStableLogarithmicFinitePowerSections (d : ℕ) : Type :=
  actualZariskiLinePowerSections (O F) (u F) d

/-- The degree-one part of the finite affine model is the genuine
global section module of the very same logarithmic line. -/
def actualStableLogarithmicFinitePowerSections_one :
    Γ(M F, (⊤ : (X F).Opens)) ≃ₗ[Γ(X F, ⊤)] actualStableLogarithmicFinitePowerSections F 1 := by
  let e := actualRankOneCoordinatesIso (O F) (C F).frame (C F).covers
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

/-- The projective spectrum of the original finite-frame logarithmic
section ring. -/
def actualStableLogarithmicFiniteFrameProj : Scheme :=
  Proj (actualZariskiLineSectionRing_grade (O F) (u F))

/-- The affine-base morphism uses the actual structure map of the
original marked family. -/
def actualStableLogarithmicFiniteFrameProj_toBase :
    actualStableLogarithmicFiniteFrameProj F ⟶ Spec (CommRingCat.of R) :=
  gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F) (u F)) ≫
    Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ F.prestable.projection.appTop)

/-- The actual original nonvanishing open of a power section in the
finite affine logarithmic frames. -/
abbrev actualStableLogarithmicFiniteNonvanishing {d : ℕ}
    (s : actualStableLogarithmicFinitePowerSections F d) : (X F).Opens :=
  actualZariskiLinePowerSections_nonvanishing (O F) (u F) (d := d) s

/-- The precise coverage needed for the original finite-frame model. -/
def actualStableLogarithmicFiniteFrameProj_hasPositiveCover : Prop :=
  actualZariskiLineSectionProj_hasPositiveCover (O F) (u F)

/-- If the genuine positive powers cover by affine nonvanishing opens,
the original stable curve is reconstructed from its own logarithmic Proj. -/
def actualStableLogarithmicFiniteFrameProj_reconstruction
    (hAffine : ∀ (d : ℕ), 0 < d → ∀ s : actualStableLogarithmicFinitePowerSections F d,
      IsAffineOpen (actualStableLogarithmicFiniteNonvanishing F s))
    (hcover : actualStableLogarithmicFiniteFrameProj_hasPositiveCover F) :
    X F ≅ actualStableLogarithmicFiniteFrameProj F :=
  actualZariskiLineSectionProj_reconstruction (O F) (u F)
    (fun i => by
      change IsAffineOpen ((⊤ : (X F).Opens) ⊓ O F i)
      rw [top_inf_eq]
      exact ((C F).opens i).property)
    (fun i j => by
      change IsAffineOpen ((⊤ : (X F).Opens) ⊓ (O F i ⊓ O F j))
      rw [top_inf_eq]
      exact actualStableLogarithmicFiniteFrames_overlap F (C F) i j)
    (fun i j => (actualOpenFrameTransition (O F) (C F).frame i j).isUnit)
    (fun a => hAffine a.1 a.1.2 a.2) hcover

/-- The actual reconstruction keeps the original stable marked family's
projection to the original affine base. -/
theorem actualStableLogarithmicFiniteFrameProj_reconstruction_over
    (hAffine : ∀ (d : ℕ), 0 < d → ∀ s : actualStableLogarithmicFinitePowerSections F d,
      IsAffineOpen (actualStableLogarithmicFiniteNonvanishing F s))
    (hcover : actualStableLogarithmicFiniteFrameProj_hasPositiveCover F) :
    (actualStableLogarithmicFiniteFrameProj_reconstruction F hAffine hcover).hom ≫
      actualStableLogarithmicFiniteFrameProj_toBase F = F.prestable.projection := by
  let p := F.prestable.projection
  change (actualZariskiLineSectionProj_reconstruction (O F) (u F) _ _ _ _ hcover).hom ≫
    gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F) (u F)) ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.appTop) = p
  rw [← Category.assoc, actualZariskiLineSectionProj_reconstruction_over, Spec.map_comp,
    ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
