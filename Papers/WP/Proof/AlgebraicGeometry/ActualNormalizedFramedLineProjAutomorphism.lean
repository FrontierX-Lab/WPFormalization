import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedFramedLineProjReconstruction
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjGroundIso

/-! The actual relative line reconstruction is natural for normalized curve automorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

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
private abbrev R := actualAffineSectionRing (r q i) O (u M O F)
private abbrev G := actualNormalizedFramedLineGrade q i M O F

variable (hO : iSup O = ⊤) (a : N (A := A) ≅ N (A := A))
    (ha : a.hom ≫ r q i = r q i) (b : (Scheme.Modules.pullback a.hom).obj M ≅ M)

/-- Pullback of the actual framed line gives the graded algebra action on the normalized curve. -/
def actualNormalizedFramedLineAutomorphism_ringEquiv : R q i M O F ≃ₐ[K] R q i M O F :=
  actualRankOneSectionRing_groundIsoOfTotalIso O F O F (r q i) (r q i) a.hom b hO hO ha

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsNoetherian X]
  [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced A] [IsProper q]
  [IsClosedImmersion i] [(N (A := A)).IsSeparated] [Finite ι] in
/-- The same pullback preserves every original homogeneous piece in both directions. -/
theorem actualNormalizedFramedLineAutomorphism_mem_grade (d : ℕ) (x : R q i M O F) :
    actualNormalizedFramedLineAutomorphism_ringEquiv q i M O F hO a ha b x ∈ G q i M O F d ↔
      x ∈ G q i M O F d :=
  actualRankOneSectionRing_groundIsoOfTotalIso_mem_grade O F O F
    (r q i) (r q i) a.hom b hO hO ha d x

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
-- The raw reconstruction and actual affine ground comparison use the same original line.
/-- The induced Proj map reconstructs the original normalized component automorphism. -/
theorem actualNormalizedFramedLineProjAutomorphism_natural
    (hNodal : AtWorstNodal q) (hComp : Set.range i ∈ irreducibleComponents X)
    (hAffine : ∀ j, IsAffineOpen (O j)) (z : ActualLineRationalZero (r q i) M) :
    let E := actualNormalizedFramedLineProj_reconstruction q i M O F hNodal hComp hO hAffine z
    let e := actualNormalizedFramedLineAutomorphism_ringEquiv q i M O F hO a ha b
    let he := actualNormalizedFramedLineAutomorphism_mem_grade q i M O F hO a ha b
    E.inv ≫ (projectiveIsoOfDegreeAgreement e.toRingEquiv he).inv = a.hom ≫ E.inv := by
  dsimp only
  have hPositive : actualZariskiLineSectionProj_hasPositiveCover O (u M O F) := by
    intro x
    obtain ⟨d, hd, s, _, hs⟩ := actualNormalizedFramedLine_hasAffinePositiveCover
      q i M O F hNodal hComp hO z x
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hs
    exact ⟨d, hd, s, j, hj⟩
  let t := actualZariskiLineSectionProj_comparison O (u M O F)
    (fun j k => (actualOpenFrameTransition O F j k).isUnit) hPositive
  let I := actualAffineSectionRing_groundProjIso (r q i) O (u M O F)
  have hReconstruction :
      (actualNormalizedFramedLineProj_reconstruction q i M O F hNodal hComp hO hAffine z).inv =
        t ≫ I.inv := rfl
  rw [hReconstruction]
  let e := actualRankOneSectionRing_groundIsoOfTotalIso O F O F
    (r q i) (r q i) a.hom b hO hO ha
  let he := actualRankOneSectionRing_groundIsoOfTotalIso_mem_grade O F O F
    (r q i) (r q i) a.hom b hO hO ha
  let P := projectiveIsoOfDegreeAgreement e.toRingEquiv he
  change (t ≫ I.inv) ≫ P.inv = a.hom ≫ (t ≫ I.inv)
  rw [Category.assoc]
  exact actualRankOneSectionProj_comparison_groundIsoOfTotalIso
    (r q i) (r q i) O F O F a.hom b hO hO ha hPositive hPositive

end WP.AlgebraicGeometry.MarkedCurves
