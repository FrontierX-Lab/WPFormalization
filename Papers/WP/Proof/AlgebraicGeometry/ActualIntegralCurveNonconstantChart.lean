import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineProductChartDimension
import Mathlib.AlgebraicGeometry.FunctionField

/-! The original affine chart of an integral curve has a nonconstant
morphism to the literal projective line over its original ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1200000 in
-- Separate the closed chart point from the chart generic point using the original prime ideal.
/-- Every original integral curve of dimension one has an actual nonempty
open affine chart with a nonconstant morphism to its original projective line. -/
theorem exists_actualIntegralCurve_nonconstantProjectiveLineChart
    {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) (hDim : topologicalKrullDim X = 1) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U)
      (a : U.toScheme ⟶ projectiveLine K), U.ι ≫ q = a ≫ lineStructureMorphism K ∧
        ∃ x y : ↥U.toScheme, a x ≠ a y := by
  have hn : ∃ x : X, x ≠ genericPoint ↥X := by
    by_contra! h
    let : Subsingleton ↥X := ⟨fun x y => (h x).trans (h y).symm⟩
    have hZ := topologicalKrullDim_zero_of_discreteTopology ↥X
    rw [hDim] at hZ
    norm_num at hZ
  obtain ⟨x, hx⟩ := hn
  let W := (X.affineCover.f (X.affineCover.idx x)).opensRange
  let A := Γ(X, W)
  let j : Spec A ⟶ X := (actualOriginalSpecChartCover X).f x
  let : IsOpenImmersion j :=
    inferInstanceAs (IsOpenImmersion ((actualOriginalSpecChartCover X).f x))
  have hmem : x ∈ j.opensRange := actualOriginalSpecChartCover_mem x
  obtain ⟨u, hu⟩ := hmem
  let : Nonempty ↥(Spec A) := ⟨u⟩
  let : IsIntegral (Spec A) := isIntegral_of_isOpenImmersion j
  let : IsDomain A := (affine_isIntegral_iff A).mp inferInstance
  let w : ↥(Spec A) := (⊥ : PrimeSpectrum A)
  have hw : j w = genericPoint ↥X := by
    simpa only [genericPoint_eq_bot_of_affine] using genericPoint_eq_of_isOpenImmersion j
  have hne : u.asIdeal ≠ ⊥ := by
    intro h
    apply hx
    rw [← hu, ← hw]
    exact congrArg j (PrimeSpectrum.ext h)
  obtain ⟨r, hr, hr0⟩ := (u.asIdeal : Submodule A A).ne_bot_iff.mp hne
  let α := Spec.preimage (j ≫ q)
  let φ := CommRingCat.ofHom (Polynomial.eval₂RingHom α.hom r)
  have hφ : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = j ≫ q := by
    rw [← Spec.map_preimage (j ≫ q), ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro k
    exact Polynomial.eval₂_C α.hom r
  have h0 : Polynomial.X ∈ (Spec.map φ u).asIdeal := by
    change Polynomial.eval₂ α.hom r Polynomial.X ∈ u.asIdeal
    rwa [Polynomial.eval₂_X]
  have h1 : Polynomial.X ∉ (Spec.map φ w).asIdeal := by
    change Polynomial.eval₂ α.hom r Polynomial.X ∉ (⊥ : Ideal A)
    rwa [Polynomial.eval₂_X, Ideal.mem_bot]
  have hSep : Spec.map φ u ≠ Spec.map φ w := fun h => h1 (h ▸ h0)
  let U := j.opensRange
  let e := j.isoOpensRange
  let c := linePolynomialChart K false
  let a := e.inv ≫ Spec.map φ ≫ c
  have hIn : e.inv ≫ j = U.ι := by
    have h : e.hom ≫ U.ι = j := j.isoOpensRange_hom_ι
    exact (congrArg (e.inv ≫ ·) h).symm.trans (e.inv_hom_id_assoc U.ι)
  have ha : U.ι ≫ q = a ≫ lineStructureMorphism K := by
    rw [← hIn, Category.assoc]
    simp only [a, c, Category.assoc, linePolynomialChart_ground, hφ]
  have hU : IsAffineOpen U := isAffineOpen_opensRange j
  let hN : Nonempty U := ⟨⟨x, hu ▸ Set.mem_range_self u⟩⟩
  refine ⟨U, hU, hN, a, ha, e.hom u, e.hom w, ?_⟩
  have hComp : e.hom ≫ a = Spec.map φ ≫ c := e.hom_inv_id_assoc _
  have hComp_apply (z : ↥(Spec A)) : a (e.hom z) = c (Spec.map φ z) := by
    rw [← Scheme.Hom.comp_apply, hComp]
    rfl
  rw [hComp_apply, hComp_apply]
  exact fun h => hSep (c.isOpenEmbedding.injective h)

end WP.AlgebraicGeometry.MarkedCurves
