import Papers.WP.Proof.Statements.V5.Foundations.Repr.CohomologicalDefinitions

/-! Exact classical propositions on supplied cohomological integrals.

A definition of a proposition asserts no inhabitant. In particular, none of
these laws is claimed for arbitrary DMClasses. The conditional theorems below
retain the existing realization interfaces, whose classical fields remain
unproved actual-geometry obligations. They only transport supplied identities;
they do not prove the classical theorems for actual moduli spaces.
-/
noncomputable section
universe u v
namespace WP.V5.Task2.Foundations.Repr
open WP WP.External
open scoped BigOperators

/-- String, dilaton, DVV, both bases, symmetry and all zero conventions for the
supplied common integral family. This is a classical mathematical specification,
not an assumption added to DMFamily and not a theorem about every such family. -/
def ClassicalPsiIdentities (D : DMFamily.{u}) : Prop :=
  let psi := geometricPsi D
  (∀ g d, (¬ Stable g d.length ∨ (∃ k ∈ d, k < 0) ∨
    d.sum ≠ (3*(g:ℤ)-3+d.length)) → psi g d = 0) ∧
  (∀ g d e, d.Perm e → psi g d = psi g e) ∧
  psi 0 [0,0,0] = 1 ∧ psi 1 [1] = 1/24 ∧
  (∀ g d, Stable g d.length →
    psi g (0::d) = ∑ j ∈ Finset.range d.length, psi g (d.set j (d[j]!-1))) ∧
  (∀ g d, Stable g d.length →
    psi g (1::d) = (2*(g:ℝ)-2+d.length)*psi g d) ∧
  (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) →
    2 ≤ complexity g (d.length+1) →
    weighted psi g ((pivot:ℤ)::d) = dvvRHS psi g pivot d)

/-- The literal H5 formula, including odd factorials, deficit, signs and every
multiplicity factorial, as a proposition about supplied cohomological integrals. -/
def ClassicalMixedTransform (D : DMFamily.{u}) : Prop :=
  ∀ (g n : ℕ) (d : Fin n → ℕ), Stable g n →
    (∑ i, d i ≤ dimension g n) →
    geometricBracket (D g n) d /
      ((4:ℝ)^(∑ i, d i)*(2*Real.pi^2)^(dimension g n-∑ i, d i)) =
      (∏ i : Fin n, (oddFactorial (d i):ℝ)) *
        geometricKappaPsiSum D g (List.ofFn d)

/-- The exact Wolpert class identity and physical-2L finite volume polynomial,
retaining the existing measurable WP family and its common intersection data.
No global geometric family or classical proof is asserted by this definition. -/
def ClassicalVolumeIntersection (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) : Prop :=
  ∀ g n : ℕ, Stable g n → 1 ≤ n →
    (G.classes g n).wpClass = (2*Real.pi^2) • (G.classes g n).kappa₁ ∧
    ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) →
      wpVolume G g n (fun i => 2*L i) = halfLengthPolynomial (G.classes g n) L

/-- Conditional transport of the already supplied PsiTheory laws through the
existing pure-identification interface. This is not an actual-DM DVV proof. -/
theorem classicalPsiIdentities_of_realization (P : PsiTheory)
    (R : IntersectionRealization.{u} P) : ClassicalPsiIdentities R.classes := by
  unfold ClassicalPsiIdentities
  rw [geometricPsi_eq_model P R]
  exact ⟨P.vanish,P.symmetry,P.base₀,P.base₁,P.string,P.dilaton,P.dvv⟩

/-- Conditional transport of the existing KMZ field to the literal H5 bracket.
The geometric identification and KMZ field stay explicit in R. -/
theorem classicalMixedTransform_of_realization (P : PsiTheory)
    (R : IntersectionRealization.{u} P) : ClassicalMixedTransform R.classes := by
  intro g n d hs hd
  rw [WP.Geometry.geometricBracket_eq_model P R g n d hs hd]
  have h := mixed_transform P g (List.ofFn d)
    (by simpa only [List.length_ofFn] using hs)
    (by simpa only [List.length_ofFn, List.sum_ofFn] using hd)
  simpa only [List.sum_ofFn, List.length_ofFn, deficit, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, geometricKappaPsiSum, geometricPsi_eq_model P R, kappaPsiSum, pure]
    using h

/-- Half-length conversion of the existing WP polynomial field. Its classical
content is still assumed in G; this is no theorem constructing actual WP data. -/
theorem classicalVolumeIntersection_of_geometry (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) : ClassicalVolumeIntersection P G := by
  intro g n hs _
  refine ⟨(G.classes g n).wolpert, ?_⟩
  intro L hL
  have hLength (i : Fin n) : 0 ≤ 2 * L i := mul_nonneg (by norm_num) (hL i)
  rw [wpVolume, G.volume_polynomial g n _ hs hLength, halfLengthPolynomial]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hScale : (2 : ℝ) ^ (2 * d i) = 4 ^ d i := by
    rw [pow_mul]
    norm_num
  rw [mul_pow, hScale, mul_div_mul_left _ _ (by positivity)]

end WP.V5.Task2.Foundations.Repr
