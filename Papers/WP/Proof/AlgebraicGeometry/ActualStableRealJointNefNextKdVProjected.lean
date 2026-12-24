import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVProjection

/-! The projected second difference at every genus and all pairs of degrees. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

theorem projected_pair_second (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) (n m : ℕ) :
    12 * (pair P g (n + 2) m - 2 * pair P g (n + 1) (m + 1) + pair P g n (m + 2)) =
      6 * jetDouble g n m (jetTermC P (g - 1)) - jetDouble g n m (jetTerm P g) -
        jetDouble g m n (jetTerm P g) := by
  rw [← jetDouble_swap g n m (jetTerm P g)]
  simp only [jetDouble, pair, F, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h := weighted_two_point_second P hg (n + a) (m + b)
  rw [normalized_perm P g (List.Perm.swap (n + a + 2) (m + b) []) 0,
    normalized_perm P g (List.Perm.swap (n + a + 1) (m + b + 1) []) 0,
    normalized_perm P g (List.Perm.swap (n + a) (m + b + 2) []) 0] at h
  rw [show n + 2 + a = n + a + 2 by omega, show n + 1 + a = n + a + 1 by omega,
    show m + 1 + b = m + b + 1 by omega, show m + 2 + b = m + b + 2 by omega]
  linear_combination realCoeff (barK 0) a * realCoeff (barK 0) b * h

def projectedB (P : PsiTheory) (h i : ℕ) := F h (rawJetB P h) (i - 1)

def projectedC (P : PsiTheory) (h i : ℕ) := F h (rawJetC P h) (i - 1)

def projectedD (P : PsiTheory) (h i : ℕ) := F h (rawJetD P h) (i - 1)

theorem jetDouble_DB (P : PsiTheory) (g n m : ℕ) :
    jetDouble g n m (jetTerm P g) = ∑ j ∈ Finset.range (g + 1),
      projectedD P j (n + 1) * projectedB P (g - j) (m + 1) := by
  exact jetDouble_product (rawJetD P) (rawJetB P)
    (fun j k hk => rawJetD_excess P j k (by omega))
    (fun j k hk => rawJetB_excess P j k (by omega)) le_rfl n m

theorem jetDouble_CC (P : PsiTheory) (g n m : ℕ) :
    jetDouble g n m (jetTermC P (g - 1)) = ∑ j ∈ Finset.range (g - 1 + 1),
      projectedC P j (n + 1) * projectedC P (g - 1 - j) (m + 1) := by
  exact jetDouble_product (rawJetC P) (rawJetC P) (rawJetC_excess P)
    (rawJetC_excess P) (Nat.sub_le g 1) n m

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
