import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPrescribedCartierPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineSectionFiniteZeroLocus

/-! Removing a genuine nonempty finite closed support from the actual
normalized component leaves an affine open of that same curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The complement of the image of any actual nonempty finite closed
subscheme of a normalized original component is affine. -/
theorem actualNodalNormalizedComponent_finiteClosedSupport_complement_isAffine
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X A : Scheme.{0}} [IsNoetherian X]
    [IsReduced X] [IsReduced A] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    let _ : IsIntegral A := actualReducedClosedComponent_isIntegral i hI
    let N := actualIntegralSchemeNormalization A
    ∀ {D : Scheme.{0}} [Finite ↥D] [Nonempty ↥D] (j : D ⟶ N) [IsClosedImmersion j],
      IsAffineOpen (⟨(Set.range j)ᶜ,
        j.isClosedEmbedding.isClosed_range.isOpen_compl⟩ : N.Opens) := by
  intro hA N D _ _ j _
  let _ : IsIntegral A := hA
  let ν := actualIntegralSchemeNormalizationMap A
  let r := ν ≫ i ≫ q
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let _ : IsProper r := inferInstanceAs (IsProper (ν ≫ (i ≫ q)))
  let _ : N.IsSeparated := by
    constructor
    have hrs : IsSeparated (r ≫ terminal.from (Spec (CommRingCat.of K))) := inferInstance
    rw [terminal.comp_from] at hrs
    exact hrs
  let p (x : D) := finiteReducedScheme_rationalPoint (j ≫ r) x ≫ j
  have hp (x : D) : p x ≫ r = 𝟙 _ := by
    rw [show p x ≫ r = finiteReducedScheme_rationalPoint (j ≫ r) x ≫ (j ≫ r) by
      exact Category.assoc _ _ _]
    exact finiteReducedScheme_rationalPoint_ground _ x
  have hF (x : D) : ∃ U : N.Opens, IsAffineOpen U ∧ (U : Set N) = (Set.range (p x))ᶜ := by
    obtain ⟨f, _, hfin, hf⟩ :=
      exists_actualNodalNormalizedComponent_finiteProjectiveLineMap_prescribedPole
        q hNodal i hI (p x) (hp x)
    let _ : IsFinite f := hfin
    exact ⟨_, (isAffineOpen_opensRange (linePolynomialChart K false)).preimage f, hf⟩
  choose U hU hSet using hF
  have hEqual : (⟨(Set.range j)ᶜ,
      j.isClosedEmbedding.isClosed_range.isOpen_compl⟩ : N.Opens) = ⨅ x, U x := by
    apply SetLike.coe_injective
    rw [Opens.coe_iInf]
    ext y
    change y ∉ Set.range j ↔ y ∈ ⋂ x, (U x : Set N)
    simp only [Set.mem_iInter, hSet, Set.mem_compl_iff]
    constructor
    · intro hy x hv
      obtain ⟨v, hv⟩ := hv
      apply hy
      refine ⟨x, ?_⟩
      change j (finiteReducedScheme_rationalPoint (j ≫ r) x v) = y at hv
      rwa [finiteReducedScheme_rationalPoint_apply] at hv
    · intro hy hv
      obtain ⟨x, hx⟩ := hv
      apply hy x
      refine ⟨IsLocalRing.closedPoint K, ?_⟩
      change j (finiteReducedScheme_rationalPoint (j ≫ r) x _) = y
      rw [finiteReducedScheme_rationalPoint_apply, hx]
  rw [hEqual]
  exact IsAffineOpen.iInf hU

/-- An original nonzero framed power section on the actual normalized
component has an affine nonvanishing open if it vanishes somewhere. -/
theorem actualNodalNormalizedComponent_nonvanishing_isAffine_of_nonemptyZeros
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X A : Scheme.{0}} [IsNoetherian X]
    [IsReduced X] [IsReduced A] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    let _ : IsIntegral A := actualReducedClosedComponent_isIntegral i hI
    let N := actualIntegralSchemeNormalization A
    ∀ {ι : Type} (O : ι → N.Opens) (u : ∀ a b, Γ(N, O a ⊓ O b)) {d : ℕ}
      (s : actualZariskiLinePowerSections O u d), s ≠ 0 →
      ((actualZariskiLinePowerSections_nonvanishing O u s : Set N)ᶜ).Nonempty →
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s) := by
  intro hA N ι O u d s hs hZ
  let _ : IsIntegral A := hA
  let ν := actualIntegralSchemeNormalizationMap A
  let r := ν ≫ i ≫ q
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let _ : IsProper r := inferInstanceAs (IsProper (ν ≫ (i ≫ q)))
  have hAd := actualNodal_closedComponent_dimension_eq_one q hNodal i hI
  have hNd := actualIntegralCurveNormalization_dimension_eq_one (i ≫ q) hAd
  let D := actualZariskiLinePowerSections_reducedZeroScheme O u s
  let j := actualZariskiLinePowerSections_reducedZeroSchemeι O u s
  let _ : Finite D := actualZariskiLinePowerSections_reducedZeroScheme_finite O u s r hNd.le hs
  have hR : Set.range j = (actualZariskiLinePowerSections_nonvanishing O u s : Set N)ᶜ :=
    actualZariskiLinePowerSections_reducedZeroSchemeι_range O u s
  let _ : Nonempty D := by
    obtain ⟨x, hx⟩ := hZ
    obtain ⟨z, _⟩ := hR.symm ▸ hx
    exact ⟨z⟩
  have h := actualNodalNormalizedComponent_finiteClosedSupport_complement_isAffine q hNodal i hI j
  convert h using 1
  apply SetLike.coe_injective
  change (actualZariskiLinePowerSections_nonvanishing O u s : Set N) = (Set.range j)ᶜ
  rw [hR, compl_compl]

end WP.AlgebraicGeometry.MarkedCurves
