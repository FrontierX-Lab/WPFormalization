import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.CycleCharpoly

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset Matrix Polynomial

def positiveMatrixEigenvalueCount {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : ℝ) : ℕ :=
  (univ.filter (fun i => 0<hA.eigenvalues i ∧ hA.eigenvalues i≤u)).card

lemma cycle_eigenvalue_multiset (m : ℕ) [NeZero m] :
    univ.val.map (fun k : ZMod m => cycleFrequencyValue m k.val)=
      univ.val.map (cycleLaplacian_posSemidef m).isHermitian.eigenvalues := by
  classical
  have hh := (cycleLaplacian_posSemidef m).isHermitian.roots_charpoly_eq_eigenvalues
  rw [cycleLaplacian_charpoly,Polynomial.roots_prod] at hh
  · simpa only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,RCLike.ofReal_real_eq_id,
      Function.id_comp] using hh
  · exact prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _)

lemma cycle_count_eq_frequencies (m : ℕ) [NeZero m] (u : ℝ) :
    positiveMatrixEigenvalueCount (cycleLaplacian_posSemidef m).isHermitian u=
      cyclePositiveFrequencyCount m u := by
  classical
  have hmul := congrArg (fun s : Multiset ℝ => (s.filter (fun x => 0<x ∧ x≤u)).card)
    (cycle_eigenvalue_multiset m)
  simp only [Multiset.filter_map,Multiset.card_map] at hmul
  have he : (univ.filter (fun k : ZMod m => 0<cycleFrequencyValue m k.val ∧ cycleFrequencyValue m k.val≤u)).card=
      positiveMatrixEigenvalueCount (cycleLaplacian_posSemidef m).isHermitian u := by
    exact hmul
  rw [←he]
  unfold cyclePositiveFrequencyCount
  symm
  apply card_equiv (ZMod.finEquiv m).toEquiv
  intro j
  have hval : ((ZMod.finEquiv m) j).val=j.val := by
    cases m with
    | zero => exact (NeZero.ne (0:ℕ) rfl).elim
    | succ n => rfl
  simp only [mem_filter,mem_univ,true_and]
  change (0<cycleFrequencyValue m j.val ∧ cycleFrequencyValue m j.val≤u)↔
    (0<cycleFrequencyValue m ((ZMod.finEquiv m) j).val ∧ cycleFrequencyValue m ((ZMod.finEquiv m) j).val≤u)
  rw [hval]

/-- An actual-matrix bound with zero excluded and the two-edge length-two cycle retained. -/
theorem cycle_positive_matrix_count_bound (m : ℕ) [NeZero m] (u : ℝ) (hu : 0≤u) :
    (positiveMatrixEigenvalueCount (cycleLaplacian_posSemidef m).isHermitian u:ℝ)≤
      (m:ℝ)*Real.sqrt u/2 := by
  rw [cycle_count_eq_frequencies]
  exact cycle_positive_frequency_count_bound m u hu

end WP.V5.CoefficientsVolume.GraphCycleLowCount
