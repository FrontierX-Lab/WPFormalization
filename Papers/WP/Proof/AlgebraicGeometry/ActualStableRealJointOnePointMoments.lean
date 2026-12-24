import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointRow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! The actual integral and the degree row forced by an intersection realization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

def moment (D : DMClasses.{0} 2 1) (k : ℕ) : ℝ :=
  D.integral (D.kappa₁ ^ (4-k) * D.psi 0 ^ k)

theorem degree_of_transform (D : DMClasses.{0} 2 1) (ψ : List ℤ → ℝ)
    (k : ℕ) (hk : k ≤ 4)
    (h : mixedIntegral D (dimension 2 1 - ∑ _ : Fin 1, k) (fun _ => k) /
      (dimension 2 1 - ∑ _ : Fin 1, k).factorial =
      ∑ l ∈ backgrounds (deficit 2 (List.ofFn (fun _ : Fin 1 => k))),
        ψ ((List.ofFn (fun _ : Fin 1 => k) ++ backgroundDegrees l).map Int.ofNat) *
        ∏ i : Fin (deficit 2 (List.ofFn (fun _ : Fin 1 => k))),
          (((-1 : ℝ)^(i.val+2)/(i.val+1).factorial)^(l i))/(l i).factorial) :
    moment D k = ((4-k).factorial : ℝ) * weightedBackground ψ (4-k) := by
  have hz : ((4-k).factorial : ℝ) ≠ 0 := by positivity
  rw [mul_comm, ← div_eq_iff hz, moment, weightedBackground, show 4-(4-k) = k by omega]
  have he : List.ofFn (fun _ : Fin 1 => k) = [k] := by simp
  have hf : deficit 2 [k] = 4 - k := by simp [deficit, dimension]
  rw [he, hf] at h
  simp only [Fin.sum_univ_one, mixedIntegral, Fin.prod_univ_one, List.cons_append,
    List.nil_append] at h
  exact h

theorem geometric_row (k : ℕ) (hk : k ≤ 4) :
    moment (cohomologyData 2 1) k =
      row (geometricPsi 2 [4]) (geometricPsi 2 [2,3]) (geometricPsi 2 [2,2,2]) k := by
  have hs (n : ℕ) : Stable 2 n := by unfold Stable; omega
  refine (degree_of_transform _ (geometricPsi 2) k hk
    (cohomologyData_transform 2 1 (fun _ => k) (hs _) ?_)).trans ?_
  · rw [Fin.sum_univ_one]
    exact hk
  apply exact_row _ (fun d => geometricPsi_string _ _ (hs _)) _
    (geometricPsi_symmetry 2) k hk
  intro d
  rw [geometricPsi_dilaton 2 d (hs _)]
  norm_num

def genusTwoValue (k : ℕ) : ℝ :=
  row (1/1152) (29/5760) (7/240) k

theorem realized_row {P : PsiTheory} (J : IntersectionRealization.{0} P) (k : ℕ)
    (hk : k ≤ 4) : moment (J.classes 2 1) k = genusTwoValue k := by
  have hs (n : ℕ) : Stable 2 n := by unfold Stable; omega
  refine (degree_of_transform _ (P.psi 2) k hk
    (J.kappa_psi_transform 2 1 (fun _ => k) (hs _) ?_)).trans ?_
  · rw [Fin.sum_univ_one]
    exact hk
  rw [exact_row _ (fun d => P.string _ _ (hs _)) _ (P.symmetry 2) k hk,
    psi_2_4, psi_2_2_3, psi_2_2_2_2]
  · rfl
  intro d
  rw [P.dilaton 2 d (hs _)]
  norm_num

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
