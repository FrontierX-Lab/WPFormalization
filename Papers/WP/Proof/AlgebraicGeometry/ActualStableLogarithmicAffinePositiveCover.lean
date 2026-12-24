import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFiniteFrameProj
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover

/-! An affine positive section cover gives relative projective reconstruction
of the actual stable family over its original affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev O (i : Fin (C F).size) := ((C F).opens i).val
private abbrev u (i j : Fin (C F).size) : Γ(F.prestable.curve, O F i ⊓ O F j) :=
  actualOpenFrameTransition (O F) (C F).frame i j

/-- Each point of the original stable curve lies in an affine nonvanishing
open of some section of a positive power of the actual logarithmic line. -/
def actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover : Prop :=
  ∀ x : F.prestable.curve,
    ∃ (d : ℕ) (_ : 0 < d) (s : actualStableLogarithmicFinitePowerSections F d),
    IsAffineOpen (actualStableLogarithmicFiniteNonvanishing F s) ∧
      x ∈ actualStableLogarithmicFiniteNonvanishing F s

variable (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)

include h in
private theorem hasPositiveCover : actualStableLogarithmicFiniteFrameProj_hasPositiveCover F := by
  intro x
  obtain ⟨d, hd, s, -, hs⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hs
  exact ⟨d, hd, s, i, hi⟩

/-- Affineness of the opens in the supplied positive cover suffices to recover
the original stable total scheme as its genuine logarithmic section Proj. -/
def actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover :
    F.prestable.curve ≅ actualStableLogarithmicFiniteFrameProj F := by
  let q := F.prestable.projection
  letI : IsProper q := F.prestable.proper
  let hu := fun i j => (actualOpenFrameTransition (O F) (C F).frame i j).isUnit
  let m := actualZariskiLineSectionProj_comparison (O F) (u F) hu (hasPositiveCover F h)
  letI : IsIso m := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover (O F) (u F)
    (fun i => by
      change IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ O F i)
      rw [top_inf_eq]
      exact ((C F).opens i).property)
    (fun i j => by
      change IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ (O F i ⊓ O F j))
      rw [top_inf_eq]
      exact actualStableLogarithmicFiniteFrames_overlap F (C F) i j)
    hu q h
  exact asIso m

/-- The reconstructed projective spectrum has the same original morphism to the base. -/
theorem actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover_over :
    (actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover F h).hom ≫
      actualStableLogarithmicFiniteFrameProj_toBase F = F.prestable.projection := by
  let p := F.prestable.projection
  let hu := fun i j => (actualOpenFrameTransition (O F) (C F).frame i j).isUnit
  change actualZariskiLineSectionProj_comparison (O F) (u F) hu (hasPositiveCover F h) ≫
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F) (u F)) ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.appTop) = p
  rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over, Spec.map_comp,
    ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
