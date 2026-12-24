import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextPoleOriginal

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- Marking one unit of the full deficit counts each background
vector with its total weighted degree. -/
theorem background_mass (P : PsiTheory) (g : ℕ) (d : List ℤ) {m : ℕ}
    (t : Fin m → ℝ) :
    (m : ℝ) * finiteBackgroundAmplitude P g d m m t =
      ∑ i : Fin m, (((i.val : ℝ) + 1) * t i / oddFactorial (i.val + 2)) *
        finiteBackgroundAmplitude P g (((i.val + 2 : ℕ) : ℤ) :: d)
          m (m - (i.val + 1)) t := by
  let c := doubleWeight d
  let f := fun l : Fin m → ℕ =>
    (∏ j : Fin m, t j ^ (l j) / (l j).factorial) *
      P.psi g (d ++ (backgroundDegrees l).map Int.ofNat)
  have he (i : Fin m) :
      (((i.val : ℝ) + 1) * t i / oddFactorial (i.val + 2)) *
        finiteBackgroundAmplitude P g (((i.val + 2 : ℕ) : ℤ) :: d)
          m (m - (i.val + 1)) t =
      ∑ l ∈ backgroundVectors m m m, (((i.val : ℝ) + 1) * l i) * (c * f l) := by
    have ho : (oddFactorial (i.val + 2) : ℝ) ≠ 0 := by
      exact_mod_cast oddFactorial_ne_zero _
    have h := background_raise_psi P g d i (show i.val + 1 ≤ m by omega) le_rfl t
    unfold finiteBackgroundAmplitude
    rw [show doubleWeight (((i.val + 2 : ℕ) : ℤ) :: d) =
      oddFactorial (i.val + 2) * c by
        simp only [doubleWeight, c, List.map_cons, List.prod_cons, Int.toNat_natCast]]
    calc
      _ = (((i.val : ℝ) + 1) * c) * (t i *
          ∑ l ∈ backgroundVectors m m (m - (i.val + 1)),
            (∏ j : Fin m, t j ^ (l j) / (l j).factorial) *
            P.psi g ((((i.val + 2 : ℕ) : ℤ) :: d) ++ (backgroundDegrees l).map Int.ofNat)) := by
        rw [Finset.sum_congr rfl (fun _ _ => mul_comm _ (P.psi _ _))]
        field_simp
      _ = _ := by
        rw [h, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        unfold f
        ring
  simp_rw [he]
  rw [Finset.sum_comm]
  unfold finiteBackgroundAmplitude
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hw : ∑ i : Fin m, ((i.val : ℝ) + 1) * l i = (m : ℝ) := by
    exact_mod_cast (mem_backgroundVectors_iff m m m le_rfl l).mp hl
  rw [← Finset.sum_mul, hw]
  unfold c f
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
