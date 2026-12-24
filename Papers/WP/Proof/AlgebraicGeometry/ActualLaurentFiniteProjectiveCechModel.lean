import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechBoundedSupportModel

/-! The original two-chart Laurent difference in finitely many free coordinates
has a finite projective two-term model over the original coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry

open Finsupp

variable {R J : Type} [CommRing R] [Finite J]

private abbrev L := J × ℤ →₀ R
private abbrev U (J : Type) : Set (J × ℤ) := {i | 0 ≤ i.2}
private abbrev V (J : Type) : Set (J × ℤ) := {i | i.2 ≤ 0}
private abbrev S (D : Set (J × ℤ)) := Finsupp.supported R R D

private theorem unit_support_bound (e : L (R := R) (J := J) →ₗ[R] L (R := R) (J := J)) :
    ∃ D : ℕ, ∀ (a b : J) (k : ℤ), D < k.natAbs → e (single (a, 0) 1) (b, k) = 0 := by
  classical
  let := Fintype.ofFinite J
  let d (a : J) := (e (single (a, 0) 1)).support.sup (fun p => p.2.natAbs)
  let D := Finset.univ.sup d
  refine ⟨D, fun a b k hk => ?_⟩
  by_contra hn
  have hk' : (b, k) ∈ (e (single (a, 0) 1)).support := Finsupp.mem_support_iff.mpr hn
  have hb : k.natAbs ≤ d a :=
    Finset.le_sup (f := fun p : J × ℤ => p.2.natAbs) hk'
  exact (not_le_of_gt hk) (hb.trans (Finset.le_sup (f := d) (Finset.mem_univ _)))

private theorem band_finite (a b : ℤ) : ({i : J × ℤ | a ≤ i.2 ∧ i.2 ≤ b} : Set _).Finite := by
  refine ((Set.finite_univ (α := J)).prod (Set.finite_Icc a b)).subset ?_
  exact fun i hi => ⟨Set.mem_univ i.1, hi⟩

variable (e : L (R := R) (J := J) ≃ₗ[R] L (R := R) (J := J))

/-- The overlap transition and its inverse of a free Laurent chart
commute with all integral exponent shifts on the original basis. -/
def ActualLaurentTransitionShifts : Prop :=
  (∀ (a b : J) (m k : ℤ), e (single (a, m) 1) (b, k) = e (single (a, 0) 1) (b, k - m)) ∧
  (∀ (a b : J) (m k : ℤ),
    e.symm (single (a, m) 1) (b, k) = e.symm (single (a, 0) 1) (b, k - m))

/-- The finite Laurent cutoff preserves the literal positive and negative common tails. -/
theorem actualLaurentTwoOpenDifference_finiteProjectiveModel_preservesTail
    (hShift : ActualLaurentTransitionShifts e) :
    ∃ D : ℕ, let N : Set (J × ℤ) := {i | i.2 < -(D : ℤ)}
      ∃ (hn : N ⊆ V J) (A' : Submodule R (S (R := R) (U J) × S (R := R) (V J)))
        (B' : Submodule R (L (R := R) (J := J))),
      Module.Finite R A' ∧ Module.Projective R A' ∧ Module.Finite R B' ∧ Module.Projective R B' ∧
      ∃ (d : A' →ₗ[R] B')
        (e₀ : (S (R := R) (U J) × S (R := R) (V J)) ≃ₗ[R]
          (S (R := R) (U J) × S (R := R) N) × A')
        (e₁ : L (R := R) (J := J) ≃ₗ[R] (S (R := R) (U J) × S (R := R) N) × B'),
        (∀ s, e₁ (actualTwoOpenSupportedDifference (U J) (V J) e s) =
          (LinearMap.id.prodMap d) (e₀ s)) ∧
        (∀ t : S (R := R) (U J) × S (R := R) N, e₀
          (-t.1, Submodule.inclusion (Finsupp.supported_mono hn) t.2) = (t, 0)) ∧
        (∀ t : S (R := R) (U J) × S (R := R) N,
          e₁ ((t.1 : L (R := R) (J := J)) + e t.2) = (t, 0)) := by
  obtain ⟨D, hD⟩ := unit_support_bound e.toLinearMap
  obtain ⟨E, hE⟩ := unit_support_bound e.symm.toLinearMap
  let N : Set (J × ℤ) := {i | i.2 < -(D : ℤ)}
  let W : Set (J × ℤ) := {i | -(D : ℤ) - (E : ℤ) ≤ i.2 ∧ i.2 ≤ -1}
  have hn : N ⊆ V J := by
    intro i hi
    change i.2 < -(D : ℤ) at hi
    change i.2 ≤ 0
    omega
  have hU : (U J \ U J).Finite := by simp
  have hV : (V J \ N).Finite := by
    refine (band_finite (J := J) (-(D : ℤ)) 0).subset ?_
    intro i hi
    exact ⟨le_of_not_gt hi.2, hi.1⟩
  have hDisjoint (x : S (R := R) N) (i : J × ℤ) (hi : i ∈ U J) :
      e x i = 0 := by
    have hi₀ : 0 ≤ i.2 := hi
    let u : L (R := R) (J := J) →ₗ[R] R :=
      (Finsupp.lapply i).comp e.toLinearMap
    change u x = 0
    have hx : (x : L (R := R) (J := J)) ∈ Finsupp.supported R R N := x.property
    rw [Finsupp.supported_eq_span_single] at hx
    refine Submodule.span_induction ?_ (map_zero u)
      (fun y z _ _ hy hz => by rw [map_add, hy, hz, add_zero])
      (fun r z _ hz => by rw [map_smul, hz, smul_zero]) hx
    rintro _ ⟨a, ha, rfl⟩
    change e (single (a.1, a.2) 1) (i.1, i.2) = 0
    rw [hShift.1]
    have ha₀ : a.2 < -(D : ℤ) := ha
    have hn₀ : D < (i.2 - a.2).natAbs := by omega
    exact hD a.1 i.1 (i.2 - a.2) hn₀
  have hWindow (i : J × ℤ) (hi : i ∉ W) :
      ∃ x : S (R := R) (U J) × S (R := R) N,
        single i (1 : R) = (x.1 : L (R := R) (J := J)) + e x.2 := by
    by_cases hip : 0 ≤ i.2
    · refine ⟨(⟨single i 1, Finsupp.single_mem_supported R 1 hip⟩, 0), ?_⟩
      simp
    · have hn₀ : i.2 < -(D : ℤ) - (E : ℤ) := by
        by_contra h
        exact hi ⟨le_of_not_gt h, by omega⟩
      have hx : e.symm (single i (1 : R)) ∈ S (R := R) N := by
        rw [Finsupp.mem_supported']
        intro a ha
        change e.symm (single (i.1, i.2) 1) (a.1, a.2) = 0
        rw [hShift.2]
        have ha₀ : ¬ a.2 < -(D : ℤ) := ha
        have hk : E < (a.2 - i.2).natAbs := by omega
        exact hE i.1 a.1 (a.2 - i.2) hk
      exact ⟨(0, ⟨e.symm (single i 1), hx⟩), by simp⟩
  obtain ⟨A', B', hA, hpA, hB, hpB, d, e₀, e₁, h, hA', hB'⟩ :=
    actualTwoOpenSupportedDifference_finiteProjectiveModel_preservesTail (U J) (V J) (U J) N e
      (fun _ h => h) hn W hU hV (band_finite _ _) hDisjoint hWindow
  refine ⟨D, hn, A', B', hA, hpA, hB, hpB, d, e₀, e₁, h, ?_, hB'⟩
  intro t
  exact hA' t

/-- The actual Laurent difference has finite projective noncontractible source
and overlap terms. The chosen cutoff is obtained from the original transition
and inverse transition coefficients, over an arbitrary coefficient ring. -/
theorem actualLaurentTwoOpenDifference_finiteProjectiveModel
    (hShift : ActualLaurentTransitionShifts e) :
    ∃ (N : Set (J × ℤ)) (A' : Submodule R (S (R := R) (U J) × S (R := R) (V J)))
      (B' : Submodule R (L (R := R) (J := J))),
      Module.Finite R A' ∧ Module.Projective R A' ∧ Module.Finite R B' ∧ Module.Projective R B' ∧
      ∃ (d : A' →ₗ[R] B')
        (e₀ : (S (R := R) (U J) × S (R := R) (V J)) ≃ₗ[R]
          (S (R := R) (U J) × S (R := R) N) × A')
        (e₁ : L (R := R) (J := J) ≃ₗ[R] (S (R := R) (U J) × S (R := R) N) × B'), ∀ s,
          e₁ (actualTwoOpenSupportedDifference (U J) (V J) e s) =
            (LinearMap.id.prodMap d) (e₀ s) := by
  obtain ⟨D, _, A', B', hA, hpA, hB, hpB, d, e₀, e₁, h, _, _⟩ :=
    actualLaurentTwoOpenDifference_finiteProjectiveModel_preservesTail e hShift
  exact ⟨_, A', B', hA, hpA, hB, hpB, d, e₀, e₁, h⟩

end WP.AlgebraicGeometry
