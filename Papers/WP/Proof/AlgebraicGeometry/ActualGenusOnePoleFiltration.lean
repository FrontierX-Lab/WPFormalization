import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Pole weights for the two affine coordinate sections of an integral genus-one curve. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A B C : Type*} [Field K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

/-- Multiplying by the prescribed parameter gives the numerator on the original pole chart. -/
def ActualPoleNumerator (r : A →ₐ[K] C) (s : B →ₐ[K] C) (t : A) (d : ℕ) (f : B) (u : A) : Prop :=
  r u = r t ^ d * s f

/-- The order bound means that a numerator exists on the actual pole chart. -/
def ActualPoleOrderLE (r : A →ₐ[K] C) (s : B →ₐ[K] C) (t : A) (d : ℕ) (f : B) : Prop :=
  ∃ u, ActualPoleNumerator r s t d f u

/-- These monomials have distinct pole orders, apart from the missing simple pole. -/
def actualPoleWeightMonomials (x y : B) (d : ℕ) : Set B :=
  {f | (∃ a, 2 * a ≤ d ∧ f = x ^ a) ∨ (∃ a, 2 * a + 3 ≤ d ∧ f = x ^ a * y)}

private theorem poleWeightMonomials_mono (x y : B) {d e : ℕ} (h : d ≤ e) :
    actualPoleWeightMonomials x y d ⊆ actualPoleWeightMonomials x y e := by
  rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
  · exact Or.inl ⟨a,ha.trans h,rfl⟩
  · exact Or.inr ⟨a,ha.trans h,rfl⟩

private theorem poleOrderLE_of_zero_residue (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K)
    (t : A) (ht : IsUnit (r t)) (hKer : RingHom.ker ε.toRingHom = Ideal.span {t})
    {d : ℕ} {f : B} {u : A} (hu : ActualPoleNumerator r s t (d + 1) f u) (hε : ε u = 0) :
    ActualPoleOrderLE r s t d f := by
  have hMem : u ∈ RingHom.ker ε.toRingHom := hε
  rw [hKer] at hMem
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hMem
  refine ⟨v, ht.mul_right_inj.mp ?_⟩
  change r u = r t ^ (d + 1) * s f at hu
  rwa [hv, map_mul, pow_succ' (r t) d, mul_assoc] at hu

/-- Any genuine simple pole can be normalized using its nonzero residue. -/
theorem actualPoleOrderLE_zero_of_noNormalizedSimplePole
    (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K) (t : A)
    (ht : IsUnit (r t)) (hKer : RingHom.ker ε.toRingHom = Ideal.span {t})
    (hNoSimple : ¬ ∃ (a : A) (f : B), ActualPoleNumerator r s t 1 f (1 + t * a))
    (f : B) (hf : ActualPoleOrderLE r s t 1 f) : ActualPoleOrderLE r s t 0 f := by
  obtain ⟨u,hu⟩ := hf
  apply poleOrderLE_of_zero_residue r s ε t ht hKer hu
  by_contra hε
  let c := (ε u)⁻¹
  let w := c • u
  have hOne : ε w = 1 := by
    simp only [w, c, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hε
  have hMem : w - 1 ∈ RingHom.ker ε.toRingHom := by
    change ε (w - 1) = 0
    rw [map_sub, hOne, map_one, sub_self]
  rw [hKer] at hMem
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hMem
  have hNormalize : w = 1 + t * a := (sub_eq_iff_eq_add.mp ha).trans (add_comm _ _)
  have hPole : ActualPoleNumerator r s t 1 (c • f) w := by
    change r u = r t ^ 1 * s f at hu
    change r (c • u) = r t ^ 1 * s (c • f)
    rw [map_smul, hu, map_smul, mul_smul_comm]
  exact hNoSimple ⟨a,c • f,hNormalize ▸ hPole⟩

private theorem poleOrderLE_sub_leading (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K)
    (t : A) (ht : IsUnit (r t)) (hKer : RingHom.ker ε.toRingHom = Ideal.span {t})
    {d : ℕ} {f g : B} {u v : A}
    (hu : ActualPoleNumerator r s t (d + 1) f u)
    (hv : ActualPoleNumerator r s t (d + 1) g v) (hε : ε v = 1) :
    ActualPoleOrderLE r s t d (f - ε u • g) := by
  apply poleOrderLE_of_zero_residue r s ε t ht hKer (u := u - ε u • v)
  · change r u = r t ^ (d + 1) * s f at hu
    change r v = r t ^ (d + 1) * s g at hv
    change r (u - ε u • v) = r t ^ (d + 1) * s (f - ε u • g)
    rw [map_sub, map_smul, hu, hv, map_sub, map_smul, mul_sub, mul_smul_comm]
  · simp [hε]

private theorem poleWeightMonomial_of_order (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K)
    (t : A) (x y : B) (u v : A) (hx : ActualPoleNumerator r s t 2 x u)
    (hy : ActualPoleNumerator r s t 3 y v) (hu : ε u = 1) (hv : ε v = 1)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ (g : B) (w : A), g ∈ actualPoleWeightMonomials x y d ∧
      ActualPoleNumerator r s t d g w ∧ ε w = 1 := by
  have hPow (i : ℕ) : ActualPoleNumerator r s t (2 * i) (x ^ i) (u ^ i) := by
    change r u = r t ^ 2 * s x at hx
    change r (u ^ i) = r t ^ (2 * i) * s (x ^ i)
    simp only [map_pow, hx, mul_pow, ← pow_mul]
  by_cases hEven : d % 2 = 0
  · let a := d / 2
    have ha : d = 2 * a := by dsimp only [a]; omega
    exact ⟨x ^ a,u ^ a,Or.inl ⟨a,ha.ge,rfl⟩,ha.symm ▸ hPow a,by simp [hu]⟩
  · let a := (d - 3) / 2
    have ha : d = 2 * a + 3 := by dsimp only [a]; omega
    have hg : ActualPoleNumerator r s t d (x ^ a * y) (u ^ a * v) := by
      have h := hPow a
      change r (u ^ a) = r t ^ (2 * a) * s (x ^ a) at h
      change r v = r t ^ 3 * s y at hy
      change r (u ^ a * v) = r t ^ d * s (x ^ a * y)
      rw [ha, map_mul, h, hy, pow_add, map_mul]
      ring
    exact ⟨x ^ a * y,u ^ a * v,Or.inr ⟨a,ha.ge,rfl⟩,hg,by simp [hu,hv]⟩

set_option maxHeartbeats 650000 in
-- Compiling the induction proof also elaborates the dependent pole equations.
/-- Constants and the two normalized generators span every pole filtration piece. -/
theorem actualPoleOrderLE_mem_span_weightMonomials
    (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K) (t : A)
    (ht : IsUnit (r t)) (hKer : RingHom.ker ε.toRingHom = Ideal.span {t})
    (hConstant : ∀ f, ActualPoleOrderLE r s t 0 f → ∃ c : K, algebraMap K B c = f)
    (hNoSimple : ∀ f, ActualPoleOrderLE r s t 1 f → ActualPoleOrderLE r s t 0 f)
    (x y : B) (u v : A) (hx : ActualPoleNumerator r s t 2 x u)
    (hy : ActualPoleNumerator r s t 3 y v) (hu : ε u = 1) (hv : ε v = 1) :
    ∀ (d : ℕ) (f : B), ActualPoleOrderLE r s t d f →
      f ∈ Submodule.span K (actualPoleWeightMonomials x y d) := by
  intro d
  induction d with
  | zero =>
    intro f hf
    obtain ⟨c,rfl⟩ := hConstant f hf
    have hOne : (1 : B) ∈ Submodule.span K (actualPoleWeightMonomials x y 0) :=
      Submodule.subset_span (Or.inl ⟨0,by simp,by simp⟩)
    simpa [Algebra.smul_def] using
      (Submodule.span K (actualPoleWeightMonomials x y 0)).smul_mem c hOne
  | succ d ih =>
    intro f hf
    have hMono := Submodule.span_mono (R := K) (poleWeightMonomials_mono x y (Nat.le_succ d))
    by_cases hd : d = 0
    · subst d
      exact hMono (ih f (hNoSimple f hf))
    obtain ⟨g,w,hg,hw,hε⟩ :=
      poleWeightMonomial_of_order r s ε t x y u v hx hy hu hv (d + 1) (by omega)
    obtain ⟨u₀,hu₀⟩ := hf
    have hLower := poleOrderLE_sub_leading r s ε t ht hKer hu₀ hw hε
    have hSub := hMono (ih (f - ε u₀ • g) hLower)
    have hLead := (Submodule.span K (actualPoleWeightMonomials x y (d + 1))).smul_mem
      (ε u₀) (Submodule.subset_span hg)
    simpa only [sub_add_cancel] using
      (Submodule.span K (actualPoleWeightMonomials x y (d + 1))).add_mem hSub hLead

/-- Every function of finite pole order belongs to the algebra of the two actual generators. -/
theorem actualPoleOrderLE_mem_adjoin
    (x y : B) {d : ℕ} {f : B} (hf : f ∈ Submodule.span K (actualPoleWeightMonomials x y d)) :
    f ∈ Algebra.adjoin K ({x,y} : Set B) := by
  apply (Submodule.span_le.mpr ?_ : Submodule.span K (actualPoleWeightMonomials x y d) ≤
    (Algebra.adjoin K ({x,y} : Set B)).toSubmodule) hf
  have hx : x ∈ Algebra.adjoin K ({x,y} : Set B) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin K ({x,y} : Set B) := Algebra.subset_adjoin (by simp)
  rintro _ (⟨a,_,rfl⟩ | ⟨a,_,rfl⟩)
  · change x ^ a ∈ Algebra.adjoin K ({x,y} : Set B)
    exact pow_mem hx a
  · change x ^ a * y ∈ Algebra.adjoin K ({x,y} : Set B)
    exact mul_mem (pow_mem hx a) hy

private theorem poleWeightMonomials_five (x y : B) :
    actualPoleWeightMonomials x y 5 = Set.range (![1,x,y,x ^ 2,x * y] : Fin 5 → B) := by
  ext f
  constructor
  · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
    · have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases h with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨3, by simp⟩
    · have h : a = 0 ∨ a = 1 := by omega
      rcases h with rfl | rfl
      · exact ⟨2, by simp⟩
      · exact ⟨4, by simp⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl ⟨0,by decide,by simp⟩
    · exact Or.inl ⟨1,by decide,by simp⟩
    · exact Or.inr ⟨0,by decide,by simp⟩
    · exact Or.inl ⟨2,by decide,by simp⟩
    · exact Or.inr ⟨1,by decide,by simp⟩

set_option maxHeartbeats 650000 in
-- The coefficient simplification unfolds the powers of the two normalized numerators.
/-- Cancellation in weight six gives the actual cubic relation on the complement. -/
theorem exists_actualPolePrimitiveCubic
    (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K) (t : A)
    (ht : IsUnit (r t)) (hKer : RingHom.ker ε.toRingHom = Ideal.span {t})
    (hConstant : ∀ f, ActualPoleOrderLE r s t 0 f → ∃ c : K, algebraMap K B c = f)
    (hNoSimple : ∀ f, ActualPoleOrderLE r s t 1 f → ActualPoleOrderLE r s t 0 f)
    (x y : B) (u v : A) (hx : ActualPoleNumerator r s t 2 x u)
    (hy : ActualPoleNumerator r s t 3 y v) (hu : ε u = 1) (hv : ε v = 1) :
    ∃ c : Fin 5 → K, ∑ i, c i • (![1,x,y,x ^ 2,x * y] : Fin 5 → B) i = y ^ 2 - x ^ 3 := by
  have hNumerator : ActualPoleNumerator r s t (5 + 1) (y ^ 2 - x ^ 3) (v ^ 2 - u ^ 3) := by
    change r u = r t ^ 2 * s x at hx
    change r v = r t ^ 3 * s y at hy
    change r (v ^ 2 - u ^ 3) = r t ^ 6 * s (y ^ 2 - x ^ 3)
    simp only [map_sub, map_pow, hx, hy, mul_pow, ← pow_mul, show 3 * 2 = 6 by decide, mul_sub]
  have hResidue : ε (v ^ 2 - u ^ 3) = 0 := by simp [hu,hv]
  have hLow := poleOrderLE_of_zero_residue r s ε t ht hKer hNumerator hResidue
  have hSpan := actualPoleOrderLE_mem_span_weightMonomials r s ε t ht hKer hConstant hNoSimple
    x y u v hx hy hu hv 5 (y ^ 2 - x ^ 3) hLow
  rw [poleWeightMonomials_five] at hSpan
  exact (Submodule.mem_span_range_iff_exists_fun K).mp hSpan

end WP.AlgebraicGeometry.MarkedCurves
