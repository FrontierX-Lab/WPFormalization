import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeBackground

/-! The direction coefficient for each length and number of large insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal

open Polynomial

variable {m : ℕ} (P : PsiTheory) (g : ℕ)

def probe (n r : ℕ) (l : Fin m → ℕ) : ℝ :=
  ((ray (term P g l)).coeff n).coeff r

private theorem probe_formula (n r : ℕ) (l : Fin m → ℕ) (hn : n ≤ (degrees l).length) :
    probe P g n r l =
      if (degrees l).length = n ∧ excess (degrees l) = r then
        defect P g (degrees l) * symmetryFactor l * magnitude (backgroundDegrees l)
      else 0 := by
  obtain ⟨p,hp,hp'⟩ := ray_symbols (backgroundDegrees l)
  rw [probe,split_symbol,map_mul,ray_const,hp,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow']
  have hl : (degrees l).length = (backgroundDegrees l).length := List.length_map _
  rw [hl] at hn ⊢
  rcases hn.eq_or_lt with rfl|h
  · rw [ite_eq_left (by rfl),tsub_self,hp',coeff_C_mul_X_pow,
      show (backgroundDegrees l).map Int.ofNat = degrees l from rfl]
    by_cases he : excess (degrees l) = r
    · rw [ite_eq_left he.symm,ite_eq_left ⟨rfl,he⟩]
      rfl
    rw [ite_eq_right (Ne.symm he),ite_eq_right (fun ht => he ht.2),mul_zero]
  rw [ite_eq_right (not_le.mpr h),coeff_zero,mul_zero,
    ite_eq_right (fun ht => h.ne' ht.1)]

theorem probe_nonzero (n r : ℕ) (l : Fin m → ℕ)
    (ih : ∀ e : List ℤ, e.length < n → geometricPsi g e = P.psi g e)
    (h : probe P g n r l ≠ 0) :
    (degrees l).length = n ∧ excess (degrees l) = r ∧
      geometricPsi g (degrees l) ≠ P.psi g (degrees l) := by
  have he : geometricPsi g (degrees l) ≠ P.psi g (degrees l) := by
    intro he
    have hz : signed P g (backgroundDegrees l) = 0 := sub_eq_zero.mpr he
    exact h (by simp [probe,term,hz])
  have hn : n ≤ (degrees l).length := le_of_not_gt fun ht => he (ih _ ht)
  rw [probe_formula P g n r l hn] at h
  split at h
  next h' => exact ⟨h'.1,h'.2,he⟩
  contradiction

theorem determine (hg : 3 ≤ g) (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i)
    (hs : d.sum = 3 * (g : ℤ) - 3 + d.length)
    (ih : ∀ e : List ℤ, e.length < d.length → geometricPsi g e = P.psi g e)
    (hh : ∀ e : List ℤ, (∀ i ∈ e, 2 ≤ i) → e.length = d.length →
      excess e = excess d → e.sum = d.sum → geometricPsi g e ≠ P.psi g e → d.Perm e) :
    geometricPsi g d = P.psi g d := by
  obtain ⟨v,hv,hp⟩ := represented (3*g-3) d hd (by omega)
  have hs' := congrArg (fun p => ((ray p).coeff d.length).coeff (excess d))
    (cancel_backgrounds P g hg)
  simp only [map_sum,finsetSum_coeff,map_zero,coeff_zero] at hs'
  change ∑ l ∈ backgrounds (3*g-3), probe P g d.length (excess d) l = 0 at hs'
  rw [Finset.sum_eq_single_of_mem v hv] at hs'
  · have ht : excess (degrees v) = excess d := (hp.symm.filter _).length_eq
    rw [probe_formula P g _ _ _ hp.length_eq.le,ite_eq_left ⟨hp.length_eq.symm,ht⟩] at hs'
    have hne : symmetryFactor v ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      positivity
    have he :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hs').resolve_right (magnitude_ne _))).resolve_right hne
    exact Descendant.use_permutation P hp (sub_eq_zero.mp he)
  intro l hl hn
  by_contra h
  obtain ⟨ha,hb,hc⟩ := probe_nonzero P g _ _ l ih h
  have hu := degrees_sum l hl
  exact hn (degrees_inj _ _ ((hh (degrees l) (degrees_bound _) ha hb (by omega) hc).symm.trans hp))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
