import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover

/-! Reconstruction over the actual affine base from a covering pencil of degree-one sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type} [Finite ι]
    (p : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "G" => actualAffineSectionRing_grade p O u
local notation "H" => actualZariskiLineSectionRing_grade O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u

set_option maxRecDepth 4600 in
set_option maxHeartbeats 1500000 in
-- Keep the grading by the ground field and the grading by global functions in sync.
/-- The identification with the original Proj respects the actual structural
morphism and identifies every positive-degree standard open on the original scheme. -/
theorem exists_projIso [IsProper p] [X.IsSeparated]
    (hO : ∀ i, IsAffineOpen (O i)) (hu : ∀ i j, IsUnit (u i j))
    (s t : L 1) (hs : IsAffineOpen (D s)) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤) :
    ∃ a : X ≅ Proj G, a.hom ≫ gradedProjToCoefficients G = p ∧
      ∀ (d : ℕ) (_ : 0 < d) (x : L d), a.hom ⁻¹ᵁ Proj.basicOpen G (e d x) = D x := by
  have h : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (z : L d), IsAffineOpen (D z) ∧ x ∈ D z := by
    intro x
    have hx : x ∈ D s ⊔ D t := hc.symm ▸ Opens.mem_top _
    exact hx.elim (fun a => ⟨1, one_pos, s, hs, a⟩) (fun a => ⟨1, one_pos, t, ht, a⟩)
  have hp : actualZariskiLineSectionProj_hasPositiveCover O u := by
    intro x
    obtain ⟨d, hd, z, _, hx⟩ := h x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨d, hd, z, i, hi⟩
  let c := actualZariskiLineSectionProj_comparison O u hu hp
  let _ : IsIso c := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover O u
    (fun i => by
      change IsAffineOpen ((⊤ : X.Opens) ⊓ O i)
      rw [top_inf_eq]
      exact hO i)
    (fun i j => by
      change IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j))
      rw [top_inf_eq]
      exact (hO i).inf (hO j)) hu p h
  let I := actualAffineSectionRing_groundProjIso p O u
  refine ⟨asIso c ≪≫ I.symm, ?_, ?_⟩
  · change (c ≫ I.inv) ≫ gradedProjToCoefficients G = p
    rw [← actualAffineSectionRing_groundProjIso_toBase p O u, Category.assoc]
    change c ≫ I.inv ≫ I.hom ≫ gradedProjToCoefficients H ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.appTop) = p
    rw [I.inv_hom_id_assoc, ← Category.assoc,
      actualZariskiLineSectionProj_comparison_over O u hu hp, Spec.map_comp,
      ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro d hd x
    exact actualZariskiLineSectionProj_comparison_preimage O u x hd hu hp

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
