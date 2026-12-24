import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialDivisorTwistSection
import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalStructureDuality
import Papers.WP.Proof.AlgebraicGeometry.ActualReciprocalProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedLocalizedBases

/-! A positive-genus normalized component that meets the actual
branch-and-mark divisor has a genuine nonzero section of its
logarithmic line with zeros along that whole divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q

/-- The complete original normalized component is separated over the
original field. -/
theorem actualNormalizedComponent_isSeparated (hNodal : AtWorstNodal q) :
    (N e j).IsSeparated := by
  let _ : IsProper (r q e j) := (actualNormalizedComponentPrestableFieldFibre q e j hNodal).proper
  refine ⟨?_⟩
  rw [← terminal.comp_from (r q e j)]
  infer_instance

set_option maxHeartbeats 2000000 in
-- Transfer a nonzero true canonical section through the inclusion of the actual divisor ideal.
/-- At positive normalized genus, the actual branch-and-mark twist of
the original canonical line has a genuine nonzero section vanishing
at every normalized special point. -/
theorem actualNormalizedPositiveGenusLogarithmic_exists_nonzero_section
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hMark : ∀ k, s k ≫ q = 𝟙 _)
    (hg : 0 < Module.finrank K (nativeStructureCohomology (r q e j) 1)) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let M := actualCanonicalModuleAtlasLine A
    let D := actualNormalizedComponentSpecialDivisorι q e s j hMark
    ∃ φ : ideal D ⟶ M, φ ≠ 0 ∧ ∀ p ∈ originalNormalizedSpecialPoints q e s j,
      (Scheme.Modules.pullback p).map φ = 0 := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let M := actualCanonicalModuleAtlasLine A
  let F := (affineGroundModuleSheafFunctor (r q e j)).obj M
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  have hG : 0 < Module.finrank K (F.obj.obj (op ⊤)) := by
    change 0 < Module.finrank K
      (((affineGroundModuleSheafFunctor (r q e j)).obj (actualCanonicalModuleAtlasLine A)).obj.obj
        (op ⊤))
    rw [actualPrestableCanonicalGlobalSections_finrank (r q e j) P A]
    exact hg
  have hExists : ∃ a : F.obj.obj (op ⊤), a ≠ 0 := by
    by_contra! h
    let _ : Subsingleton (F.obj.obj (op ⊤)) := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    exact (not_lt_of_ge (Module.finrank_zero_of_subsingleton.le)) hG
  obtain ⟨a, ha⟩ := hExists
  let E := actualGlobalUnitSectionEquiv M
  let t : unit (N e j) ⟶ M := E.symm a
  have ht : t ≠ 0 := by
    intro h
    apply ha
    rw [← E.apply_symm_apply a, ← show t = E.symm a from rfl, h]
    rfl
  let U (x : N e j) := (A x).originalOpen
  have hU : iSup U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (A x).originalOpen_mem⟩
  let u (x : N e j) : unit (U x).toScheme ≅ (Scheme.Modules.pullback (U x).ι).obj M :=
    (actualCanonicalModuleAtlasLine_frame A x).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback (U x).ι).app M
  exact actualNormalizedSpecialDivisorTwist_exists_nonzero_section_vanishing_at_special
    q e s j hNodal hDim hMark U hU u t ht

end WP.AlgebraicGeometry.MarkedCurves
