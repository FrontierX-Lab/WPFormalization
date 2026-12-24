import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionAllSingularJets
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCompletedStalkJetParameters
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStalkFirstOrderJet
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalFibreCurvilinearJet

/-! The original finite flat projection can use an actual first-order
parameter at every original singular point of the nodal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.GroundSections WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

set_option maxHeartbeats 1250000 in
-- The affine stalk localization is transported together with its actual section map.
/-- A true stalk parameter at an actual rational affine point is realized
by an original section that vanishes at the point. Any prescribed affine
second-order congruence preserves the original stalk jet. -/
theorem actualAffineGerm_realizesFirstOrderJet
    (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (hV : IsAffineOpen V)
    (x : X) (hx : x ∈ V) :
    letI := actualOpenGroundAlgebra q V
    ∀ (ε : Γ(X, V) →ₐ[K] K) (_ : RingHom.ker ε.toRingHom = (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
      (u : X.presheaf.stalk x) (_ : u ∈ maximalIdeal (X.presheaf.stalk x)),
      ∃ b : Γ(X, V), b ∈ RingHom.ker ε.toRingHom ∧
        ∀ a : Γ(X, V), a - b ∈ RingHom.ker ε.toRingHom ^ 2 →
          X.presheaf.germ V x hx a - u ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  let : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  dsimp only
  intro ε hKer u hu
  let B := Γ(X, V)
  let A := X.presheaf.stalk x
  let M := RingHom.ker ε.toRingHom
  let : M.IsPrime := RingHom.ker_isPrime ε.toRingHom
  let C := Localization.AtPrime M
  let : Algebra B A := (X.presheaf.germ V x hx).hom.toAlgebra
  let : IsLocalization.AtPrime A M := by
    have hCompl : M.primeCompl = (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl := by
      ext r
      change r ∉ M ↔ r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal
      rw [show M = (hV.primeIdealOf ⟨x, hx⟩).asIdeal from hKer]
    change IsLocalization M.primeCompl A
    rw [hCompl]
    exact hV.isLocalization_stalk ⟨x, hx⟩
  let e : C ≃ₐ[B] A := IsLocalization.algEquiv M.primeCompl C A
  have he (a : B) : e (algebraMap B C a) = X.presheaf.germ V x hx a := e.commutes a
  have hu₀ : e.symm u ∈ maximalIdeal C := by
    rw [← map_ringEquiv_maximalIdeal e.symm.toRingEquiv]
    exact Ideal.mem_map_of_mem _ hu
  obtain ⟨b, hb, hJet⟩ := actualAffineCoeff_exists_eq_stalkJet ε (e.symm u) hu₀
  refine ⟨b, hb, fun a ha => ?_⟩
  have hPow : (maximalIdeal C ^ 2).map e.toRingEquiv.toRingHom = maximalIdeal A ^ 2 := by
    rw [Ideal.map_pow]
    exact congrArg (fun I : Ideal A => I ^ 2) (map_ringEquiv_maximalIdeal e.toRingEquiv)
  have h₀ := actualAffineCoeff_stalk_preserves_jet ε ha
  have h₁ : algebraMap B C a - e.symm u ∈ maximalIdeal C ^ 2 := by
    rw [show algebraMap B C a - e.symm u =
      (algebraMap B C a - algebraMap B C b) + (algebraMap B C b - e.symm u) by ring]
    exact Ideal.add_mem _ h₀ hJet
  have h₂ := Ideal.mem_map_of_mem e.toRingEquiv.toRingHom h₁
  change e (algebraMap B C a - e.symm u) ∈ _ at h₂
  rw [hPow, map_sub, he, AlgEquiv.apply_symm_apply] at h₂
  exact h₂

private theorem smoothAt_mem_smoothLocus
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]
    {x : X} (h : SmoothAt q x) : x ∈ q.smoothLocus := by
  obtain ⟨P, j, hj, z, hz, hs⟩ := h
  let : IsOpenImmersion j := hj
  let : Smooth (j ≫ q) := by
    let := hs
    exact SmoothOfRelativeDimension.smooth 1 (j ≫ q)
  rw [← hz]
  change z ∈ j ⁻¹ᵁ q.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

variable [IsAlgClosed K] [IsReduced X]

set_option maxHeartbeats 2100000 in
-- Prescribe the original stalk parameters simultaneously via the exact affine rational evaluations.
/-- There is a genuine finite flat projection of the original proper nodal
curve whose finite coordinate is an actual maximal-ideal parameter at
every original singular point. -/
theorem exists_actualNodalFiniteFlatProjection_singularParameters {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]
    (F : PrestableFieldFibre q genus) :
    ∃ (E : X ⟶ projectiveLine K) (V : X.Opens) (β : Γ(X, V)),
      E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ Flat E ∧
      E ⁻¹ᵁ (linePolynomialChart K true).opensRange = V ∧
      V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv β) ≫ linePolynomialChart K true ∧
      ∀ x : X, x ∉ q.smoothLocus → ∃ (hx : x ∈ V) (v : X.presheaf.stalk x),
        maximalIdeal (X.presheaf.stalk x) = Ideal.span {X.presheaf.germ V x hx β, v} := by
  classical
  let J := {x : X // x ∉ q.smoothLocus}
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨V, hV, hJ, ε, hKer, hProjection⟩ :=
    exists_actualNodalFiniteFlatProjection_allSingularJets q F
  let : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  have hParameters (j : J) : ∃ u v : X.presheaf.stalk j.val,
      maximalIdeal (X.presheaf.stalk j.val) = Ideal.span {u, v} := by
    rcases F.nodal j.val with hSmooth | hNode
    · exact (j.property (smoothAt_mem_smoothLocus q hSmooth)).elim
    · obtain ⟨c⟩ := hNode
      exact actualNodeNeighbourhood_stalkParameters c
  choose u v hPair using hParameters
  have hu (j : J) : u j ∈ maximalIdeal (X.presheaf.stalk j.val) :=
    (hPair j).symm ▸ Ideal.subset_span (by simp)
  choose a hVan hJet using fun j : J =>
    actualAffineGerm_realizesFirstOrderJet q V hV j.val (hJ j) (ε j) (hKer j) (u j) (hu j)
  obtain ⟨E, β, hE, hFinite, hFlat, hEV, hChart, hBeta⟩ := hProjection (fun _ => 2) a
  refine ⟨E, V, β, hE, hFinite, hFlat, hEV, hChart, fun x hs => ?_⟩
  let j : J := ⟨x, hs⟩
  refine ⟨hJ j, v j, ?_⟩
  exact actualLocalParameters_replaceModuloSquare (u j) (v j) _ (hPair j) (hJet j β (hBeta j))

end WP.AlgebraicGeometry.MarkedCurves
