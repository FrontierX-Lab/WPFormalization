/-
Released under Apache 2.0. The degree-one local-to-global argument follows the
clearing-denominator argument in NYLL, revision 0fbaf705e33806c8482dd85e169de005ba13d762,
AlgebraicCurves/Cohomology/Sheaves/Complexes/KerDSuccLeRangeD.lean (Naganori Yamaguchi;
adapted there from Anthropic FLT, retaining its Apache-2.0 attribution).
Only finite principal covers and degree one are constructed here, on Mathlib's actual tilde.
-/
import Papers.WP.Proof.AlgebraicGeometry.TildeAdditiveSheafSections
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel

/-! # Actual degree-one correction on a finite principal cover -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) {n : ℕ} (f : Fin n → R)

/-- Degree-zero cochains are actual sections on the original principal opens. -/
abbrev PrincipalCochainZero := ∀ i, sections M (PrimeSpectrum.basicOpen (f i))

/-- Degree-one cochains use all ordered pairs and the actual overlap sections. -/
abbrev PrincipalCochainOne := ∀ i j, sections M (PrimeSpectrum.basicOpen (f i * f j))

/-- The actual triple intersection maps to the first and third principal opens. -/
theorem triple_le_first_third (i j k : Fin n) :
    PrimeSpectrum.basicOpen (f i * f j * f k) ≤ PrimeSpectrum.basicOpen (f i * f k) := by
  simp only [PrimeSpectrum.basicOpen_mul]
  exact inf_le_inf inf_le_left le_rfl

/-- The actual triple intersection maps to the second and third principal opens. -/
theorem triple_le_second_third (i j k : Fin n) :
    PrimeSpectrum.basicOpen (f i * f j * f k) ≤ PrimeSpectrum.basicOpen (f j * f k) := by
  simp only [PrimeSpectrum.basicOpen_mul]
  exact inf_le_inf inf_le_right le_rfl

/-- The original alternating restriction difference, with sign `b_j-b_i`. -/
def principalCoboundary : PrincipalCochainZero M f →ₗ[R] PrincipalCochainOne M f where
  toFun b i j := res M (PrimeSpectrum.basicOpen_mul_le_right (f i) (f j)) (b j) -
    res M (PrimeSpectrum.basicOpen_mul_le_left (f i) (f j)) (b i)
  map_add' a b := by
    funext i j
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r b := by
    funext i j
    simp only [Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply]

/-- The true three-overlap cocycle equation, with the original restriction maps. -/
def IsPrincipalCocycle (c : PrincipalCochainOne M f) : Prop :=
  ∀ i j k,
    res M (triple_le_second_third f i j k) (c j k) -
      res M (triple_le_first_third f i j k) (c i k) +
      res M (PrimeSpectrum.basicOpen_mul_le_left (f i * f j) (f k)) (c i j) = 0

/-- On a chosen principal chart the explicit degree-one contraction clears denominators;
a second finite exponent kills restriction kernels on every original overlap. -/
theorem exists_power_mem_principalCoboundary (c : PrincipalCochainOne M f)
    (hc : IsPrincipalCocycle M f c) (k : Fin n) :
    ∃ N : ℕ, f k ^ N • c ∈ LinearMap.range (principalCoboundary M f) := by
  classical
  choose m a ha using fun j => (principal_restriction_conditions M (f j) (f k)).1 (-c j k)
  let N : ℕ := Finset.univ.sup m
  have hm (j : Fin n) : m j ≤ N := Finset.le_sup (Finset.mem_univ j)
  let a' : PrincipalCochainZero M f := fun j => f k ^ (N - m j) • a j
  have hloc (j : Fin n) :
      res M (PrimeSpectrum.basicOpen_mul_le_left (f j) (f k)) (a' j) =
        f k ^ N • (-c j k) := by
    dsimp [a']
    rw [map_smul, ha j, smul_smul, ← pow_add, Nat.sub_add_cancel (hm j)]
  have hdiff (i j : Fin n) :
      res M (PrimeSpectrum.basicOpen_mul_le_left (f i * f j) (f k))
          (principalCoboundary M f a' i j) =
        res M (PrimeSpectrum.basicOpen_mul_le_left (f i * f j) (f k))
          (f k ^ N • c i j) := by
    have hcycle := hc i j k
    have hneg :
        -res M (triple_le_second_third f i j k) (c j k) -
          -res M (triple_le_first_third f i j k) (c i k) =
          res M (PrimeSpectrum.basicOpen_mul_le_left (f i * f j) (f k)) (c i j) := by
      apply sub_eq_zero.mp
      calc
        _ = -(res M (triple_le_second_third f i j k) (c j k) -
            res M (triple_le_first_third f i j k) (c i k) +
            res M (PrimeSpectrum.basicOpen_mul_le_left (f i * f j) (f k)) (c i j)) := by
          abel
        _ = 0 := by rw [hcycle, neg_zero]
    calc
      _ = res M (triple_le_second_third f i j k)
            (res M (PrimeSpectrum.basicOpen_mul_le_left (f j) (f k)) (a' j)) -
          res M (triple_le_first_third f i j k)
            (res M (PrimeSpectrum.basicOpen_mul_le_left (f i) (f k)) (a' i)) := by
        change res M _ (res M _ (a' j) - res M _ (a' i)) = _
        simp only [map_sub]
        exact congrArg₂ (fun a b => a - b)
          ((res_res M _ _ (a' j)).trans (res_res M _ _ (a' j)).symm)
          ((res_res M _ _ (a' i)).trans (res_res M _ _ (a' i)).symm)
      _ = f k ^ N • (-res M (triple_le_second_third f i j k) (c j k)) -
          f k ^ N • (-res M (triple_le_first_third f i j k) (c i k)) := by
        rw [hloc j, hloc i, map_smul, map_smul, map_neg, map_neg]
      _ = _ := by rw [← smul_sub, hneg, map_smul]
  choose d hd using fun i j =>
    (principal_restriction_conditions M (f i * f j) (f k)).2
      (principalCoboundary M f a' i j - f k ^ N • c i j)
      (by rw [map_sub, hdiff i j, sub_self])
  let T : ℕ := Finset.univ.sup (fun ij : Fin n × Fin n => d ij.1 ij.2)
  have hdT (i j : Fin n) : d i j ≤ T :=
    Finset.le_sup (f := fun ij : Fin n × Fin n => d ij.1 ij.2)
      (Finset.mem_univ (i, j))
  have hzero (i j : Fin n) :
      f k ^ T • (principalCoboundary M f a' i j - f k ^ N • c i j) = 0 := by
    calc
      _ = f k ^ (T - d i j) •
          (f k ^ d i j • (principalCoboundary M f a' i j - f k ^ N • c i j)) := by
        rw [smul_smul, ← pow_add, Nat.sub_add_cancel (hdT i j)]
      _ = 0 := by rw [hd i j, smul_zero]
  refine ⟨N + T, LinearMap.mem_range.mpr ⟨f k ^ T • a', ?_⟩⟩
  rw [map_smul]
  funext i j
  have hz := hzero i j
  rw [smul_sub] at hz
  have h := sub_eq_zero.mp hz
  simpa only [Pi.smul_apply, smul_smul, ← pow_add, add_comm T N] using h

/-- Every actual degree-one cocycle on a finite principal cover of Spec R has an actual
primitive on that same cover. The result includes the zero ring and empty finite cover. -/
theorem exists_principal_primitive (hcover : Ideal.span (Set.range f) = ⊤)
    (c : PrincipalCochainOne M f) (hc : IsPrincipalCocycle M f c) :
    ∃ b : PrincipalCochainZero M f, principalCoboundary M f b = c := by
  have hcob : c ∈ LinearMap.range (principalCoboundary M f) := by
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ (Set.range f) hcover c
    rintro ⟨r, k, rfl⟩
    exact exists_power_mem_principalCoboundary M f c hc k
  exact LinearMap.mem_range.mp hcob

end WP.AlgebraicGeometry.AffineH1
