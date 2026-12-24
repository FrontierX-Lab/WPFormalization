import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGradeCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentFramedSectionsFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedFramedLineProjReconstruction
import Papers.WP.Proof.AlgebraicGeometry.ActualProjCompleteSectionEmbedding

/-! A complete high-degree line system embeds the original normalized component itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

private abbrev u (a b : ι) : Γ(N (A := A), O a ⊓ O b) := actualOpenFrameTransition O F a b
private abbrev H := actualNormalizedFramedLineGrade q i M O F
private abbrev sections (d : ℕ) := actualAffinePowerSections (r q i) O (u M O F) d
private abbrev W (k d : ℕ) := MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin k => d)
local instance (k d : ℕ) : GradedAlgebra (W (K := K) k d) := MvPolynomial.weightedGradedAlgebra _ _

set_option maxHeartbeats 1900000 in
-- The original scheme and complete section basis use the very same reconstructed Proj.
/-- The high-degree basis of literal global sections gives a closed immersion
of the original normalized curve over its original field. -/
theorem exists_actualNormalizedComponentProjectiveEmbedding
    (hNodal : AtWorstNodal q) (hComp : Set.range i ∈ irreducibleComponents X)
    (hO : iSup O = ⊤) (hAffine : ∀ j, IsAffineOpen (O j))
    (z : ActualLineRationalZero (r q i) M) {g : ℕ} (T : PrestableFieldFibre (r q i) g) :
    ∃ d : ℕ, 0 < d ∧ ∃ k : ℕ, ∃ b : Module.Basis (Fin k) K (sections q i M O F d),
      ∃ j : N (A := A) ⟶ Proj (W (K := K) k d), IsClosedImmersion j ∧
        j ≫ gradedProjToCoefficients (W (K := K) k d) = r q i ∧
        let E := actualNormalizedFramedLineProj_reconstruction q i M O F hNodal hComp hO hAffine z
        let c := actualAffineSectionRing_gradeCoordinates (r q i) O (u M O F) d
        let v (x : Fin k) := c (b x)
        let f := actualWeightedPolynomialSectionMap (H q i M O F) (fun _ => d)
          (fun x => (v x).val) (fun x => (v x).property)
        (∀ x : Proj (H q i M O F), ∃ s : W (K := K) k d d,
          x ∈ Proj.basicOpen (H q i M O F) (f s)) ∧
        ∀ {n : ℕ} {s : MvPolynomial (Fin k) K} (hs : s ∈ W (K := K) k d n) (hn : 0 < n),
          Proj.awayι (H q i M O F) (f s) (f.map_mem hs) hn ≫ E.hom ≫ j =
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s)) ≫
              Proj.awayι (W (K := K) k d) s hs hn := by
  let E := actualNormalizedFramedLineProj_reconstruction q i M O F hNodal hComp hO hAffine z
  let G := H q i M O F
  have hE : E.hom ≫ r q i = gradedProjToCoefficients G :=
    actualNormalizedFramedLineProj_reconstruction_over q i M O F hNodal hComp hO hAffine z
  let : IsProper (r q i) := T.proper
  have hProper : IsProper (E.hom ≫ r q i) := inferInstance
  let : IsProper (gradedProjToCoefficients G) := hE ▸ hProper
  let : CompactSpace ↥(Proj G) :=
    QuasiCompact.compactSpace_of_compactSpace (gradedProjToCoefficients G)
  obtain ⟨d, _, hd, ⟨C⟩⟩ := exists_actualProjUniformSpanningCharts G 1
  let : Module.Finite K (sections q i M O F d) :=
    actualPrestableFieldFibre_framedPowerSections_finite (r q i) T M O F hO d
  let k := Module.finrank K (sections q i M O F d)
  let b := Module.finBasis K (sections q i M O F d)
  let c := actualAffineSectionRing_gradeCoordinates (r q i) O (u M O F) d
  let v := b.map c
  obtain ⟨a, ha, hOver, hCover, hChart⟩ :=
    exists_actualProjCompleteSectionEmbedding G d v hd C v.span_eq
  let j := E.inv ≫ a
  have hj : j ≫ gradedProjToCoefficients (W (K := K) k d) = r q i := by
    change E.inv ≫ a ≫ gradedProjToCoefficients (W (K := K) k d) = r q i
    rw [hOver, ← hE, Iso.inv_hom_id_assoc]
  refine ⟨d, hd, k, b, j, ?_, hj, hCover, ?_⟩
  · let : IsClosedImmersion a := ha
    change IsClosedImmersion (E.inv ≫ a)
    infer_instance
  · intro n s hs hn
    change _ ≫ E.hom ≫ E.inv ≫ a = _
    rw [Iso.hom_inv_id_assoc]
    exact hChart hs hn

end WP.AlgebraicGeometry.MarkedCurves
