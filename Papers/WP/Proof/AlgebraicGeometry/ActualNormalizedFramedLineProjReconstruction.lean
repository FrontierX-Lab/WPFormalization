import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveAffineCoverFromSectionWithZero
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicZero
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedDegreeOneSectionConversion
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange

/-! The actual normalization of a component is recovered from the
section Proj of its framed positive line, independently of automorphism finiteness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X A : Scheme.{0}}
  [IsNoetherian X] [IsReduced X] [IsReduced A] [IsIntegral A]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (i : A ⟶ X) [IsClosedImmersion i]

private abbrev N := actualIntegralSchemeNormalization A
private abbrev r := actualIntegralSchemeNormalizationMap A ≫ i ≫ q

variable [(N (A := A)).IsSeparated] {ι : Type} [Finite ι]
  (M : (N (A := A)).Modules) (O : ι → (N (A := A)).Opens)
  (F : ∀ j, M.over (O j) ≅ SheafOfModules.unit ((N (A := A)).ringCatSheaf.over (O j)))

private abbrev u (a b : ι) : Γ(N (A := A), O a ⊓ O b) :=
  (actualOpenFrameTransition O F a b).val
private abbrev nu {d : ℕ} (s : actualZariskiLinePowerSections O (u M O F) d) :=
  actualZariskiLinePowerSections_nonvanishing O (u M O F) s

/-- The actual degree-by-degree coefficient grading of the normalized line. -/
abbrev actualNormalizedFramedLineGrade :=
  actualAffineSectionRing_grade (r q i) O (u M O F)

omit [(N (A := A)).IsSeparated] [Finite ι] in
/-- One true nonzero rational zero supplies the affine positive sections
needed to reconstruct the same original normalized curve. -/
theorem actualNormalizedFramedLine_hasAffinePositiveCover
    (hNodal : AtWorstNodal q) (hComp : Set.range i ∈ irreducibleComponents X)
    (hO : iSup O = ⊤) (z : ActualLineRationalZero (r q i) M) :
    ∀ x : N (A := A), ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (u M O F) d),
      IsAffineOpen (nu M O F s) ∧ x ∈ nu M O F s := by
  let s := actualFramedDegreeOneSection M O F hO z.value
  have hs : s ≠ 0 := actualFramedDegreeOneSection_nonzero M O F hO z.value z.value_ne_zero
  have hZ : ((nu M O F s : Set (N (A := A)))ᶜ).Nonempty :=
    ⟨z.point (IsLocalRing.closedPoint K),
      actualFramedDegreeOneSection_not_mem_nonvanishing_of_pullback_zero M O F hO z.point
        z.value z.value_pullback_zero _⟩
  intro x
  obtain ⟨d, hd, t, hMem, hAff⟩ :=
    actualNodalNormalizedComponent_affinePositiveCover_of_sectionWithZero q hNodal i hComp
      O (u M O F) hO (fun a b => (actualOpenFrameTransition O F a b).isUnit)
      (actualOpenFrameTransition_diagonal O F)
      (fun a b c => actualOpenFrameTransition_cocycle O F a b c inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
      Nat.one_pos s hs hZ x
  exact ⟨d, hd, t, hAff, hMem⟩

section Reconstruction

variable (hNodal : AtWorstNodal q) (hComp : Set.range i ∈ irreducibleComponents X)
  (hO : iSup O = ⊤) (hAffine : ∀ j, IsAffineOpen (O j))
  (z : ActualLineRationalZero (r q i) M)

include hNodal hComp hO z in
omit [(N (A := A)).IsSeparated] [Finite ι] in
private theorem positive :
    actualZariskiLineSectionProj_hasPositiveCover O (u M O F) := by
  intro x
  obtain ⟨d, hd, s, _, hs⟩ := actualNormalizedFramedLine_hasAffinePositiveCover
    q i M O F hNodal hComp hO z x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hs
  exact ⟨d, hd, s, j, hj⟩

set_option maxHeartbeats 1900000 in
-- Use the actual affine nonvanishing charts of the existing framed section ring.
private def geomProjIso :
    N (A := A) ≅ Proj (actualZariskiLineSectionRing_grade O (u M O F)) := by
  let ν := actualIntegralSchemeNormalizationMap A
  let : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let : IsProper (r q i) := inferInstanceAs (IsProper (ν ≫ (i ≫ q)))
  let t := actualZariskiLineSectionProj_comparison O (u M O F)
    (fun a b => (actualOpenFrameTransition O F a b).isUnit) (positive q i M O F hNodal hComp hO z)
  let : IsIso t := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover O (u M O F)
    (fun j => by simpa only [top_inf_eq] using hAffine j)
    (fun a b => by simpa only [top_inf_eq] using (hAffine a).inf (hAffine b))
    (fun a b => (actualOpenFrameTransition O F a b).isUnit) (r q i)
    (actualNormalizedFramedLine_hasAffinePositiveCover q i M O F hNodal hComp hO z)
  exact asIso t

/-- The original normalized component is the Proj of the actual affine
coefficient section ring of the same framed positive line. -/
def actualNormalizedFramedLineProj_reconstruction :
    Proj (actualNormalizedFramedLineGrade q i M O F) ≅ N (A := A) :=
  actualAffineSectionRing_groundProjIso (r q i) O (u M O F) ≪≫
    (geomProjIso q i M O F hNodal hComp hO hAffine z).symm

set_option maxHeartbeats 1900000 in
-- Compare both reconstructions over the literal normalized field projection.
/-- The original normalized section Proj reconstruction has the actual
field projection of the same normalized component. -/
theorem actualNormalizedFramedLineProj_reconstruction_over :
    (actualNormalizedFramedLineProj_reconstruction q i M O F hNodal hComp hO hAffine z).hom ≫
      r q i = gradedProjToCoefficients (actualNormalizedFramedLineGrade q i M O F) := by
  let p := r q i
  let E := geomProjIso q i M O F hNodal hComp hO hAffine z
  have he : E.hom ≫
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade O (u M O F)) ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop) = p := by
    change actualZariskiLineSectionProj_comparison O (u M O F)
      (fun a b => (actualOpenFrameTransition O F a b).isUnit)
      (positive q i M O F hNodal hComp hO z) ≫ _ = p
    rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over, Spec.map_comp,
      ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have h : E.inv ≫ p = _ :=
    (congrArg (fun t : N (A := A) ⟶ Spec (CommRingCat.of K) => E.inv ≫ t) he.symm).trans
      (E.inv_hom_id_assoc _)
  change ((actualAffineSectionRing_groundProjIso p O (u M O F)).hom ≫ E.inv) ≫ p = _
  rw [Category.assoc, h]
  exact actualAffineSectionRing_groundProjIso_toBase p O (u M O F)

end Reconstruction

end WP.AlgebraicGeometry.MarkedCurves
