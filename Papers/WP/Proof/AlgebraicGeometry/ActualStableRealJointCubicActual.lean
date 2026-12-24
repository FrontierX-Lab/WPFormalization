import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSolve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicPrimitive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicPivot

/-! Six geometric values and a single remaining DVV instance in genus three. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External.TopPairing (insertionCoeff)

open WP.Analysis.DifferentialPolynomials WP.V5.GenuineChildCut

variable (P : PsiTheory)

theorem measured_rows : Readings P := by
  exact ⟨at_cusp P (n := 1) (by decide) (r21 P),
    at_cusp P (n := 2) (by decide) (r36 P),
    at_cusp P (n := 3) (by decide) (r74 P),
    at_cusp P (n := 4) (by decide) (r139 P),
    at_cusp P (n := 5) (by decide) (r234 P),
    at_cusp P (n := 6) (by decide) (r366 P),
    at_cusp P (n := 7) (by decide) (r544 P),
    at_cusp P (n := 8) (by decide) (r780 P),
    at_cusp P (n := 9) (by decide) (r1091 P),
    at_cusp P (n := 10) (by decide) (r1498 P)⟩

theorem top_relation (d : List ℕ) :
    mixedGap P 3 d 0 = 0 ↔
      geometricPsi 3 (d.map Int.ofNat) = P.psi 3 (d.map Int.ofNat) := by
  simp [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed,defect,sub_eq_zero]

theorem six_values :
    geometricPsi 3 [2,2,2,2,2,2] = P.psi 3 [2,2,2,2,2,2] ∧
    geometricPsi 3 [2,2,2,2,3] = P.psi 3 [2,2,2,2,3] ∧
    geometricPsi 3 [2,2,2,4] = P.psi 3 [2,2,2,4] ∧
    geometricPsi 3 [2,2,3,3] = P.psi 3 [2,2,3,3] ∧
    geometricPsi 3 [2,6] = P.psi 3 [2,6] ∧
    geometricPsi 3 [7] = P.psi 3 [7] := by
  obtain ⟨a,b,c,d,_,_,e,_,_,f⟩ := solved P (measured_rows P)
  exact ⟨(top_relation P [2,2,2,2,2,2]).mp a,
    (top_relation P [2,2,2,2,3]).mp b,
    (top_relation P [2,2,2,4]).mp c,
    (top_relation P [2,2,3,3]).mp d,
    (top_relation P [2,6]).mp e,
    (top_relation P [7]).mp f⟩

theorem single (z : ℤ) : geometricPsi 3 [z] = P.psi 3 [z] := by
  by_cases hz : z = 7
  · rw [hz]
    exact (six_values P).2.2.2.2.2
  have hn : ([z] : List ℤ).sum ≠ 3 * (3 : ℤ) - 3 + ([z] : List ℤ).length := by
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  rw [geometricPsi_vanish 3 _ (.inr (.inr hn)),P.vanish 3 _ (.inr (.inr hn))]

theorem agreement_iff_pair : Agree P ↔ geometricPsi 3 [4,4] = P.psi 3 [4,4] := by
  refine ⟨fun h => h _, fun he => ?_⟩
  have hz := (top_relation P [4,4]).mpr he
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := solved P (measured_rows P)
  apply of_top P
  exact ⟨a,b,c,d,by linarith only [e,hz],by linarith only [f,hz],g,
    by linarith only [h,hz],by linarith only [i,hz],hz,j⟩

def FourFour : Prop :=
  weighted geometricPsi 3 [4,4] = dvvRHS geometricPsi 3 4 [4]

theorem agreement_iff_pivot : Agree P ↔ FourFour :=
  (agreement_iff_pair P).trans
    (short_iff P (single P 7) 4 [4] (by decide) (by simp)).symm

theorem higher_iff_pivot : Cutting.HigherBoundary ↔ FourFour ∧ FromFour := by
  rw [higher_split,agreement_iff_pivot]

theorem dvv_empty (pivot : ℕ) :
    weighted geometricPsi 3 [(pivot : ℤ)] = dvvRHS geometricPsi 3 pivot [] :=
  (short_iff topologicalPsiTheory (single topologicalPsiTheory 7)
    pivot [] (by decide) (by simp)).mpr (single topologicalPsiTheory _)

theorem dvv_two_six : weighted geometricPsi 3 [2,6] = dvvRHS geometricPsi 3 2 [6] :=
  (short_iff topologicalPsiTheory (single topologicalPsiTheory 7) 2 [6] (by decide)
    (by simp)).mpr (six_values topologicalPsiTheory).2.2.2.2.1

theorem dvv_of_pivot (h : FourFour) (pivot : ℕ) (d : List ℤ)
    (h₀ : ∀ k ∈ d, 0 ≤ k) (hc : 2 ≤ complexity 3 (d.length + 1)) :
    weighted geometricPsi 3 ((pivot : ℤ) :: d) = dvvRHS geometricPsi 3 pivot d :=
  actual_dvv_three topologicalPsiTheory ((agreement_iff_pivot _).mpr h) pivot d h₀ hc

theorem volume_of_pivot (h : FourFour) {n : ℕ} (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure 3 n L Set.univ).toReal = boundaryValue 3 n L :=
  actual_volume_three topologicalPsiTheory ((agreement_iff_pivot _).mpr h) L hL

private theorem pair_small (a b : ℤ) (ha : 0 ≤ a) (hle : a ≤ 2) (hs : a + b = 8) :
    geometricPsi 3 [a,b] = P.psi 3 [a,b] := by
  have hs₀ : Stable 3 [b].length := by unfold Stable; omega
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · rw [geometricPsi_string 3 [b] hs₀,P.string 3 [b] hs₀]
    simp [single P]
  · rw [geometricPsi_dilaton 3 [b] hs₀,P.dilaton 3 [b] hs₀,single P]
  rw [show b = 6 by omega]
  exact (six_values P).2.2.2.2.1

theorem pair_iff (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    geometricPsi 3 [a,b] = P.psi 3 [a,b] ↔
      (a + b = 8 → 3 ≤ a → 3 ≤ b → FourFour) := by
  constructor
  · intro h hs hl hr
    apply (agreement_iff_pivot P).mp
    apply (agreement_iff_pair P).mpr
    have of35 (he : geometricPsi 3 [3,5] = P.psi 3 [3,5]) :
        geometricPsi 3 [4,4] = P.psi 3 [4,4] := by
      have ht := (top_relation P [3,5]).mpr he
      obtain ⟨_,_,_,_,_,_,_,_,hi,_⟩ := solved P (measured_rows P)
      exact (top_relation P [4,4]).mp (by linarith only [ht,hi])
    rcases (show (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) ∨ (a = 4 ∧ b = 4) by omega)
      with hh|hh|hh
    · obtain ⟨rfl,rfl⟩ := hh
      exact of35 h
    · obtain ⟨rfl,rfl⟩ := hh
      rw [geometricPsi_symmetry 3 _ _ (List.Perm.swap _ _ []),
        P.symmetry 3 _ _ (List.Perm.swap _ _ [])] at h
      exact of35 h
    obtain ⟨rfl,rfl⟩ := hh
    exact h
  intro h
  by_cases hs : a + b = 8
  · rcases (show a ≤ 2 ∨ b ≤ 2 ∨ (3 ≤ a ∧ 3 ≤ b) by omega) with he|he|⟨hl,hr⟩
    · exact pair_small P a b ha he hs
    · rw [geometricPsi_symmetry 3 _ _ (List.Perm.swap _ _ []),
        P.symmetry 3 _ _ (List.Perm.swap _ _ [])]
      exact pair_small P b a hb he (by omega)
    exact (agreement_iff_pivot P).mpr (h hs hl hr) _
  have hn : [a,b].sum ≠ 3 * (3 : ℤ) - 3 + [a,b].length := by
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  rw [geometricPsi_vanish 3 _ (.inr (.inr hn)),P.vanish 3 _ (.inr (.inr hn))]

theorem dvv_singleton_iff (pivot : ℕ) (b : ℤ) (hb : 0 ≤ b) :
    weighted geometricPsi 3 [(pivot : ℤ),b] = dvvRHS geometricPsi 3 pivot [b] ↔
      ((pivot : ℤ) + b = 8 → 3 ≤ (pivot : ℤ) → 3 ≤ b → FourFour) :=
  (short_iff topologicalPsiTheory (single topologicalPsiTheory 7) pivot [b] (by simp)
    (by simpa using hb)).trans (pair_iff topologicalPsiTheory _ b (by omega) hb)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
