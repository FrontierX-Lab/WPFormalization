import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.Intersection.ShiftedRecursion

/-! Abstract cohomological statement layer for v5 Section4.

The existing DMClasses supplies a commutative real cohomology algebra, named
class roles and a linear pairing. It also assumes dimension vanishing and the
classical Wolpert equality. It does not construct a DM stack, cotangent line
bundle, logarithmic kappa class, orbifold pairing, or actual WP family.
All definitions below are exact expressions in that supplied common data.
No numerical PsiTheory is identified with actual geometry by a definition.
-/
noncomputable section
universe u v
namespace WP.V5.Task2.Foundations.Repr
open WP WP.External
open scoped BigOperators

/-- A common family of the existing abstract cohomological data; no instance is chosen. -/
abbrev DMFamily := ∀ g n : ℕ, DMClasses.{u} g n

/-- The unweighted pure integral in the supplied cohomology algebra. -/
def pureIntegral (D : DMFamily.{u}) (g : ℕ) (d : List ℕ) : ℝ :=
  (D g d.length).integral (∏ i : Fin d.length, (D g d.length).psi i ^ d[i])

/-- The mixed integral with the source's unstable-factor zero convention.
Wrong top degree vanishes by DMClasses.dimension_vanish, not by a new axiom. -/
def stableMixedIntegral (D : DMFamily.{u}) (g n m : ℕ) (d : Fin n → ℕ) : ℝ :=
  if Stable g n then mixedIntegral (D g n) m d else 0

/-- Signed degrees implement exactly the unstable and negative-degree zero convention.
For stable nonnegative tuples the value is the supplied unweighted pure integral. -/
def geometricPsi (D : DMFamily.{u}) (g : ℕ) (d : List ℤ) : ℝ :=
  if Stable g d.length ∧ (∀ k ∈ d, 0 ≤ k) then
    pureIntegral D g (d.map Int.toNat)
  else 0

/-- The source's boundary polynomial at half lengths L, so that physical lengths are 2L.
The bracket is the existing exact cohomological normalization. No WP equality
is built into this polynomial definition. -/
def halfLengthPolynomial {g n : ℕ} (D : DMClasses.{u} g n) (L : Fin n → ℝ) : ℝ :=
  ∑ d ∈ degreeTuples g n, geometricBracket D d *
    ∏ i : Fin n, L i^(2*d i)/((2*d i+1).factorial : ℝ)

/-- The finite KMZ sum uses the same supplied integral family in every enlarged
marking space. Its coefficients are the literal (-1)^k/(k-1)! multiplicities. -/
def geometricKappaPsiSum (D : DMFamily.{u}) (g : ℕ) (d : List ℕ) : ℝ :=
  ∑ l ∈ backgrounds (deficit g d),
    geometricPsi D g ((d ++ backgroundDegrees l).map Int.ofNat) *
      ∏ i : Fin (deficit g d),
        (((-1 : ℝ)^(i.val+2)/(i.val+1).factorial)^(l i))/(l i).factorial

/-- A transparent normalization lemma for the existing bracket, with the exact deficit. -/
theorem geometric_bracket_formula {g n : ℕ} (D : DMClasses.{u} g n)
    (d : Fin n → ℕ) (hs : Stable g n) (hd : ∑ i, d i ≤ dimension g n) :
    geometricBracket D d =
      (∏ i, (oddFactorial (d i) : ℝ)) * (4:ℝ)^(∑ i, d i) *
      (2*Real.pi^2)^(dimension g n-∑ i, d i) *
      (mixedIntegral D (dimension g n-∑ i, d i) d /
        ((dimension g n-∑ i, d i).factorial : ℝ)) := by
  have h : Stable g n ∧ ∑ i, d i ≤ dimension g n := ⟨hs,hd⟩
  simp only [geometricBracket, ite_eq_left h]

/-- The existing realization's pure identification extends to every nonnegative
tuple by its genuine dimension-vanishing law. This is conditional transport. -/
theorem pureIntegral_eq_model (P : PsiTheory) (R : IntersectionRealization.{u} P)
    (g : ℕ) (d : List ℕ) (hs : Stable g d.length) :
    pureIntegral R.classes g d = pure P g d := by
  let a : Fin d.length → ℕ := fun i => d[i]
  have ha : List.ofFn a = d := List.ofFn_getElem
  by_cases h : (∑ i, a i) = dimension g d.length
  · have he := R.pure_identification g d.length a hs h
    rw [ha] at he
    exact he
  · have hvan := (R.classes g d.length).dimension_vanish 0 a (by simpa only [zero_add] using h)
    rw [pow_zero, one_mul] at hvan
    change (R.classes g d.length).integral (∏ i : Fin d.length, (R.classes g d.length).psi i ^ a i) = _
    rw [hvan]
    symm
    apply P.vanish g _ (Or.inr (Or.inr ?_))
    rw [sum_map_int, List.length_map]
    intro hsum
    unfold dimension at h
    unfold Stable at hs
    have hD : d.sum = 3*g+d.length-3 := by omega
    apply h
    rwa [← List.sum_ofFn, ha]

/-- Equality with a numerical model requires the existing full realization
parameter. This theorem does not construct such a parameter for actual DM spaces. -/
theorem geometricPsi_eq_model (P : PsiTheory) (R : IntersectionRealization.{u} P) :
    geometricPsi R.classes = P.psi := by
  funext g d
  unfold geometricPsi
  by_cases hs : Stable g d.length
  · by_cases hn : ∀ k ∈ d, 0 ≤ k
    · rw [ite_eq_left ⟨hs, hn⟩, pureIntegral_eq_model P R g _ (by simpa only [List.length_map] using hs)]
      rw [pure, map_ofNat_toNat d hn]
    · rw [ite_eq_right (fun h => hn h.2)]
      symm
      apply P.vanish g d (Or.inr (Or.inl ?_))
      push Not at hn
      exact hn
  · rw [ite_eq_right (fun h => hs h.1), P.vanish g d (Or.inl hs)]

end WP.V5.Task2.Foundations.Repr
