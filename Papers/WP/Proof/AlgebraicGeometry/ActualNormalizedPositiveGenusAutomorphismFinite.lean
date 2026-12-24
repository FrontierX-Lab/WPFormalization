import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLogarithmicLineAutomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentProjectiveEmbedding
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedFramedLineProjAutomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentTangentRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantDualNumberRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineGenericEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualCompleteSectionEvaluatedPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualCompleteSectionMatrixAction
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedProjectiveAutomorphismFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralAffineCoverGround

/-! Positive-genus normalized components have finite original special-point stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsNoetherian X] [IsReduced X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev A := actualReducedCurveComponent (e j)
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev N := actualIntegralSchemeNormalization (A e j)
private abbrev r := actualIntegralSchemeNormalizationMap (A e j) ≫ i e j ≫ q
private abbrev points := originalNormalizedSpecialPoints q e s j
private abbrev logLine := actualNormalizedLogarithmicLine q e s j

omit [IsAlgClosed K] in
private theorem point_over (p : points q e s j) : p.val ≫ r q e j = 𝟙 _ := by
  have hp := p.property.1
  change p.val ≫ (Sigma.ι (fun j => N e j) j ≫
      actualReducedCurveComponentNormalizationMap e) ≫ q = 𝟙 _ at hp
  rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc] at hp
  exact hp

private abbrev positiveGenus :=
  2 ≤ Module.finrank K (nativeStructureCohomology (r q e j) 1) ∨
    (0 < Module.finrank K (nativeStructureCohomology (r q e j) 1) ∧
      (points q e s j).Nonempty)

set_option maxHeartbeats 1700000 in
-- Use the two original positivity cases before any finiteness of automorphisms is assumed.
private theorem rational_zero (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (hG : positiveGenus q e s j) :
    Nonempty (ActualLineRationalZero (r q e j) (logLine q e s j hMark hNodal)) := by
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let : IsProper (r q e j) := P.proper
  rcases hG with hg | ⟨hg, p, hp⟩
  · let : JacobsonSpace ↥(N e j) := LocallyOfFiniteType.jacobsonSpace (r q e j)
    obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ (α := N e j))
      Set.univ_nonempty isClosed_univ.isLocallyClosed
    let p := pointOfClosedPoint (r q e j) x hx
    have hp : p ≫ r q e j = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    obtain ⟨v, hv, hz⟩ :=
      exists_actualNormalizedLogarithmicSection_zeroAtRationalPoint_of_genus_ge_two
        q e s j hMark hNodal hDim hg p hp
    exact ⟨⟨p, hp, v, hv, hz⟩⟩
  · obtain ⟨v, hv, hz⟩ :=
      exists_actualNormalizedLogarithmicSection_zeroAtSpecialPoint_of_positive_genus
        q e s j hMark hNodal hDim hg p hp
    exact ⟨⟨p, point_over q e s j ⟨p, hp⟩, v, hv, hz⟩⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3900000 in
-- All comparisons use the same normalized component and its genuine branch-and-mark divisor.
/-- A normalized component of genus at least two, or of positive genus
with an original special point, has a finite group fixing its original special points. -/
theorem finite_actualNormalizedPositiveGenus_markedAutomorphisms
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (hG : positiveGenus q e s j)
    {l : ℕ} (p : Fin l ≃ points q e s j) :
    Finite (MarkedFamilyIso (r q e j) (r q e j) (fun k => (p k).val) (fun k => (p k).val)) := by
  classical
  let Z := N e j
  let q₀ := r q e j
  let m₀ (k : Fin l) := (p k).val
  have hm₀ (k : Fin l) : m₀ k ≫ q₀ = 𝟙 _ := point_over q e s j (p k)
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let : IsProper q₀ := P.proper
  let : Z.IsSeparated := actualNormalizedComponent_isSeparated q e j hNodal
  let L := logLine q e s j hMark hNodal
  let z₀ := (rational_zero q e s j hMark hNodal hDim hG).some
  obtain ⟨c, U, hCover, hNonempty, ⟨F⟩⟩ :=
    exists_actualNormalizedLogarithmicLine_finiteAffineFrames q e s j hMark hNodal hDim
  let O (a : Fin c) := (U a).val
  let η (a b : Fin c) : Γ(Z, O a ⊓ O b) := (actualOpenFrameTransition O F a b).val
  have hAffine (a : Fin c) : IsAffineOpen (O a) := (U a).property
  have hComp : Set.range (i e j) ∈ irreducibleComponents X := by
    change Set.range (actualReducedCurveComponentι (e j)) ∈ irreducibleComponents X
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    exact (e j).property
  obtain ⟨d, hd, k, B, τ, hτ, hτOver, hτCover, hτChart⟩ :=
    exists_actualNormalizedComponentProjectiveEmbedding q (i e j) L O F hNodal hComp
      hCover hAffine z₀ P
  let : IsClosedImmersion τ := hτ
  let : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin k => d)) :=
    MvPolynomial.weightedGradedAlgebra _ _
  let G := actualNormalizedFramedLineGrade q (i e j) L O F
  let E := actualNormalizedFramedLineProj_reconstruction q (i e j) L O F
    hNodal hComp hCover hAffine z₀
  let b := B.map (actualAffineSectionRing_gradeCoordinates q₀ O η d)
  let C := actualSchemeOpenCoverOfFrames O hCover
  let Q (a : C.I₀) : Type := Γ(Z, O a)
  let : ∀ a : C.I₀, CommRing (Q a) := fun a => inferInstanceAs (CommRing Γ(Z, O a))
  let : ∀ a : C.I₀, IsDomain (Q a) :=
    fun a => actualIntegralAffineFrame_isDomain O a (hNonempty a)
  let : ∀ a : C.I₀, Algebra K (Q a) := fun a => actualAffineFrameGround q₀ O a
  let CE (a : C.I₀) := (hAffine a).isoSpec
  have hCE (a : C.I₀) : C.f a ≫ q₀ = (CE a).hom ≫ Spec.algebraMap K (Q a) :=
    actualAffineFrameGround_over q₀ O a (hAffine a)
  have hProjOver : E.hom ≫ q₀ = gradedProjToCoefficients G :=
    actualNormalizedFramedLineProj_reconstruction_over q (i e j) L O F
      hNodal hComp hCover hAffine z₀
  have hChart :
      ActualProjChartReadout (actualCompleteSectionCoordinates G d b) (E.hom ≫ τ) := hτChart
  let x : Z := Classical.choice (inferInstance : Nonempty Z)
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top x)
  let W : Z.Opens := ⊤ ⊓ O a
  let : Nonempty W := ⟨⟨x, ⟨Opens.mem_top x, ha⟩⟩⟩
  let := actualFramedLineGenericGround q₀ O a
  let ev := actualFramedLineGenericEvaluation q₀ O η a
  let w := actualCompleteSectionEvaluatedCoordinates G d b ev
  have hv : LinearIndependent K w := by
    have hw : w = fun i => actualFramedLineGenericCoefficient q₀ O η a d (B i) :=
      funext fun i => actualFramedLineGenericEvaluation_grade q₀ O η a d (B i)
    rw [hw]
    exact actualFramedLineGenericCoefficient_linearIndependent q₀ O η
      (fun i j => (actualOpenFrameTransition O F i j).isUnit) hNonempty a d B B.linearIndependent
  obtain ⟨a₀, _⟩ := actualWeightedProjective_variableCover d hd (τ x)
  have hNZ : w a₀ ≠ 0 := hv.ne_zero a₀
  let z := actualCompleteSectionEvaluatedPoint G d b ev a₀ (isUnit_iff_ne_zero.mpr hNZ) hd
  have hz : (z ≫ E.hom) ≫ q₀ = Spec.algebraMap K Z.functionField := by
    rw [Category.assoc, hProjOver]
    exact actualCompleteSectionEvaluatedPoint_over G d b ev a₀ (isUnit_iff_ne_zero.mpr hNZ) hd
  have hzChart := actualCompleteSectionEvaluatedPoint_comp G d b ev a₀
    (isUnit_iff_ne_zero.mpr hNZ) hd (E.hom ≫ τ) hChart
  have hRigid := actualConstantDualNumber_hom_eq_id_of_original q₀ m₀ hm₀ (by
    intro a ha hClosed hMarks
    refine actualNormalizedComponentDualNumberAutomorphism_hom_eq_id_of_positive_genus
      q e s j hMark hNodal hDim hG a hClosed ha fun y => ?_
    rw [← p.apply_symm_apply y]
    exact hMarks (p.symm y))
  refine finite_actualMarkedProjectiveAutomorphisms (K := K) (L := Z.functionField) (n := k)
    d q₀ τ hτOver C Q CE hCE
    m₀ hm₀ hRigid w hv a₀ hNZ hd (z ≫ E.hom) hz
    (by simpa only [Category.assoc] using hzChart) fun f => ?_
  have hFixed : ∀ y ∈ points q e s j, y ≫ f.iso.hom = y := by
    intro y hy
    have h := f.marks (p.symm ⟨y, hy⟩)
    simpa only [m₀, p.apply_symm_apply] using h
  let β := (actualNormalizedLogarithmicLineAutomorphism_of_fixingPoints
    q e s j hMark hNodal hDim f.iso f.hom_over hFixed).some
  let g := actualNormalizedFramedLineAutomorphism_ringEquiv q (i e j) L O F
    hCover f.iso f.hom_over β
  let hg := actualNormalizedFramedLineAutomorphism_mem_grade q (i e j) L O F
    hCover f.iso f.hom_over β
  let M := actualCompleteSectionMatrix G d b g hg
  let N := actualCompleteSectionInverseMatrix G d b g hg
  let hMN := actualCompleteSectionMatrix_mul_inverse G d b g hg
  let hNM := actualCompleteSectionInverseMatrix_mul_matrix G d b g hg
  let v := actualWeightedProjectiveMatrixIso d M N hMN hNM
  let t := projectiveIsoOfDegreeAgreement g.toRingEquiv hg
  have hActual : E.inv ≫ t.inv = f.iso.hom ≫ E.inv :=
    actualNormalizedFramedLineProjAutomorphism_natural q (i e j) L O F hCover
      f.iso f.hom_over β hNodal hComp hAffine z₀
  have hLinear : t.inv ≫ E.hom ≫ τ = (E.hom ≫ τ) ≫ v.hom :=
    actualCompleteSectionMatrix_equivariance G d b g hg (E.hom ≫ τ) hChart
      (fun p : MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin k => d) d => p.val)
      (fun p => p.property) hd hτCover
  refine ⟨⟨(M, N), hMN, hNM⟩, ?_⟩
  change f.iso.hom ≫ τ = τ ≫ v.hom
  calc
    f.iso.hom ≫ τ = (f.iso.hom ≫ E.inv) ≫ E.hom ≫ τ := by
      rw [Category.assoc, Iso.inv_hom_id_assoc]
    _ = E.inv ≫ (t.inv ≫ E.hom ≫ τ) := by rw [← hActual, Category.assoc]
    _ = τ ≫ v.hom := by rw [hLinear, ← Category.assoc, Iso.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
