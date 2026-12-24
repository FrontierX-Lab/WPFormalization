import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteProjectionJets
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularLocusFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteMapFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineClosedPointEvaluation

/-! All singular points of the original proper nodal curve admit simultaneous
prescribed jets for a genuine finite flat projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.GroundSections WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X]

set_option maxHeartbeats 1700000 in
-- The singular points retain their actual affine section-ring ideals in the common chart.
/-- A finite flat projection can prescribe independent original jets
at every point outside a given open containing all component generic points. -/
theorem exists_actualNodalFiniteFlatProjection_allJetsOutsideGenericOpen {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) (G : X.Opens)
    (hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X), hZ.1.genericPoint ∈ G) :
    let J := {x : X // x ∉ G}
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (hJ : ∀ j : J, j.val ∈ V),
      letI := actualOpenGroundAlgebra q V
      ∃ ε : J → (Γ(X, V) →ₐ[K] K),
        (∀ j, RingHom.ker (ε j).toRingHom = (hV.isoSpec.hom ⟨j.val, hJ j⟩).asIdeal) ∧
        ∀ (m : J → ℕ) (a : J → Γ(X, V)),
          ∃ (E : X ⟶ projectiveLine K) (β : Γ(X, V)),
            E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ Flat E ∧
            E ⁻¹ᵁ (linePolynomialChart K true).opensRange = V ∧
            V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv β) ≫ linePolynomialChart K true ∧
            ∀ j, β - a j ∈ RingHom.ker (ε j).toRingHom ^ m j := by
  classical
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let J := {x : X // x ∉ G}
  let : Finite J := (actualNodalCurve_outsideGenericOpen_finite q F.nodal G hGeneric).to_subtype
  obtain ⟨f, _, hFinite, hCover, hMeets⟩ :=
    exists_actualNodalCurve_finiteProjectiveLineMap_polesInGenericOpen q F G hGeneric
  let : IsFinite f := hFinite
  let V := f ⁻¹ᵁ (linePolynomialChart K true).opensRange
  let : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  have hV : IsAffineOpen V := (isAffineOpen_opensRange (linePolynomialChart K true)).preimage f
  have hJ (j : J) : j.val ∈ V :=
    (show j.val ∈ V ⊔ G from hCover.symm ▸ Set.mem_univ _).resolve_right j.property
  have hz (j : J) : IsClosed ({V.ι ⟨j.val, hJ j⟩} : Set X) :=
    actualNodalCurve_pointOutsideGenericOpen_closed q F.nodal G hGeneric j.val j.property
  choose ε hKer using fun j : J =>
    exists_actualAffineClosedPointEvaluation q V hV ⟨j.val, hJ j⟩ (hz j)
  have hInj : Function.Injective (fun j => RingHom.ker (ε j).toRingHom) := by
    intro i j hij
    change RingHom.ker (ε i).toRingHom = RingHom.ker (ε j).toRingHom at hij
    rw [hKer i, hKer j] at hij
    have h : hV.isoSpec.hom ⟨i.val, hJ i⟩ = hV.isoSpec.hom ⟨j.val, hJ j⟩ :=
      PrimeSpectrum.ext hij
    have h' := hV.isoSpec.hom.isOpenEmbedding.injective h
    exact Subtype.ext (congrArg (fun x : V.toScheme => V.ι x) h')
  refine ⟨V, hV, hJ, ε, hKer, fun m a => ?_⟩
  obtain ⟨E, β, hE, hEF, hEV, hEChart, hJets⟩ :=
    exists_actualNodalFiniteProjection_prescribedAffineJets q F f hMeets ε hInj m a
  let : IsFinite E := hEF
  exact ⟨E, β, hE, hEF, actualNodalCurve_finiteProjectiveLineMap_flat q F E, hEV, hEChart, hJets⟩

/-- All original singular points lie in a single original affine chart whose
closed points can be given independent jets by a finite flat map to the
original projective line. The exact inverse image and coordinate are retained. -/
theorem exists_actualNodalFiniteFlatProjection_allSingularJets {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]
    (F : PrestableFieldFibre q genus) :
    let J := {x : X // x ∉ q.smoothLocus}
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (hJ : ∀ j : J, j.val ∈ V),
      letI := actualOpenGroundAlgebra q V
      ∃ ε : J → (Γ(X, V) →ₐ[K] K),
        (∀ j, RingHom.ker (ε j).toRingHom = (hV.isoSpec.hom ⟨j.val, hJ j⟩).asIdeal) ∧
        ∀ (m : J → ℕ) (a : J → Γ(X, V)),
          ∃ (E : X ⟶ projectiveLine K) (β : Γ(X, V)),
            E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ Flat E ∧
            E ⁻¹ᵁ (linePolynomialChart K true).opensRange = V ∧
            V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv β) ≫ linePolynomialChart K true ∧
            ∀ j, β - a j ∈ RingHom.ker (ε j).toRingHom ^ m j := by
  apply exists_actualNodalFiniteFlatProjection_allJetsOutsideGenericOpen q F q.smoothLocus
  intro Z hZ
  exact actualNodal_componentGenericPoint_mem_smoothLocus q F.nodal hZ
    (hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ))

end WP.AlgebraicGeometry.MarkedCurves
