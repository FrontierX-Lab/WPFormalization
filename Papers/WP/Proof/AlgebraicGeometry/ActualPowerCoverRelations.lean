import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical

/-! An affine cover by homogeneous sections admits homogeneous power
relations with one exponent for any prescribed finite linear system. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry DirectSum HomogeneousIdeal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A I J : Type} [CommRing R] [CommRing A] [Algebra R A]
    {G : ℕ → Submodule R A} [GradedAlgebra G] {d : ℕ} {s : I → A} {u : J → A}

private theorem radical (hd : 0 < d) (hs : ∀ i, s i ∈ G d)
    (hc : ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i)) {a : A} (ha : a ∈ G d) :
    a ∈ (Ideal.span (Set.range s)).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨hle, hp⟩
  by_contra h
  have hne : ¬irrelevant G ≤ Ideal.homogeneousCore G P := by
    intro he
    exact h (Ideal.toIdeal_homogeneousCore_le G P (he (mem_irrelevant_of_mem G hd ha)))
  let x : ProjectiveSpectrum G :=
    ⟨Ideal.homogeneousCore G P, hp.homogeneousCore, hne⟩
  obtain ⟨i, hi⟩ := hc x
  exact hi (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hs i⟩
    (hle (Ideal.mem_span_range_self (x := i))))

private theorem project [Fintype I] (hs : ∀ i, s i ∈ G d)
    {e : ℕ} {x : A} (hx : x ∈ G (e + d)) (h : x ∈ Ideal.span (Set.range s)) :
    ∃ a : I → G e, ∑ i, (a i).val * s i = x := by
  obtain ⟨c, he⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  have h' := congrArg (GradedRing.proj G (e + d)) he
  rw [map_sum, GradedRing.proj_apply G _ x, decompose_of_mem_same G hx] at h'
  refine ⟨fun i => decompose G (c i) e, Eq.trans ?_ h'⟩
  exact Finset.sum_congr rfl fun i _ => (coe_decompose_mul_add_of_right_mem G (hs i)).symm

/-- The same auxiliary high degree works for all the generators. This
allows the covering condition to be transported using two finite matrices. -/
theorem exists_actualPowerCoverRelations [Fintype I] [Finite J]
    (hd : 0 < d) (hs : ∀ i, s i ∈ G d) (hu : ∀ j, u j ∈ G d)
    (hc : ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i)) :
    ∃ m : ℕ, ∀ n, m ≤ n → ∀ j, ∃ a : I → G (n • d),
      ∑ i, (a i).val * s i = u j ^ (n + 1) := by
  classical
  let := Fintype.ofFinite J
  choose k hk using fun j => Ideal.mem_radical_iff.mp (radical hd hs hc (hu j))
  refine ⟨Finset.univ.sup k, ?_⟩
  intro n hn j
  apply project hs
  · have h := SetLike.pow_mem_graded (n + 1) (hu j)
    rwa [add_smul, one_smul] at h
  · have hj := (Finset.le_sup (f := k) (Finset.mem_univ j)).trans (hn.trans (Nat.le_succ n))
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hj
    change n + 1 = k j + l at hl
    rw [hl, pow_add]
    exact Ideal.mul_mem_right _ _ (hk j)

/-- The transported identities guarantee coverage at every prime,
including primes of nonreduced coefficient algebras. -/
theorem actualPowerCover_of_relations [Fintype I]
    (hu : ∀ x : Proj G, ∃ j, x ∈ Proj.basicOpen G (u j)) (n : ℕ)
    (h : ∀ j, ∃ a : I → A, ∑ i, a i * s i = u j ^ (n + 1)) :
    ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i) := by
  intro x
  obtain ⟨j, hj⟩ := hu x
  obtain ⟨a, ha⟩ := h j
  let P := (show ProjectiveSpectrum G from x).asHomogeneousIdeal.toIdeal
  by_contra! he
  have hm (i : I) : s i ∈ P := by
    by_contra hi
    exact he i hi
  apply hj
  have hp : P.IsPrime := (show ProjectiveSpectrum G from x).isPrime
  apply hp.mem_of_pow_mem (n := n + 1)
  rw [← ha]
  exact P.sum_mem fun i _ => P.mul_mem_left _ (hm i)

end WP.AlgebraicGeometry.MarkedCurves
