import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.CycleCount

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset Matrix SimpleGraph

lemma matrix_zero_count_eq_kernel {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (univ.filter (fun i : n => hA.eigenvalues i=0)).card=Module.finrank ℝ A.toLin'.ker := by
  classical
  have hr := A.rank_eq_finrank_range_toLin (Pi.basisFun ℝ n) (Pi.basisFun ℝ n)
  change A.rank=Module.finrank ℝ A.toLin'.range at hr
  have hn := LinearMap.finrank_range_add_finrank_ker A.toLin'
  simp only [Module.finrank_fintype_fun_eq_card] at hn
  have he := hA.rank_eq_card_non_zero_eigs
  rw [Fintype.card_subtype] at he
  change A.rank=(univ.filter (fun i : n => ¬hA.eigenvalues i=0)).card at he
  have hp := card_filter_add_card_filter_not (s:=univ) (fun i : n => hA.eigenvalues i=0)
  simp only [card_univ] at hp
  omega

lemma graph_zero_count_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) :
    (univ.filter (fun i : V => (G.isHermitian_lapMatrix ℝ).eigenvalues i=0)).card=1 := by
  classical
  have : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.choice hG.nonempty)⟩
  rw [matrix_zero_count_eq_kernel,←G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance,fun y => Subsingleton.elim y _⟩

lemma cycle_frequency_zero_iff (m : ℕ) [NeZero m] (k : ZMod m) :
    cycleFrequencyValue m k.val=0 ↔ k=0 := by
  constructor
  · intro hz
    by_contra hk
    have hk0 : 0<k.val := Nat.pos_of_ne_zero (fun he => hk ((ZMod.val_eq_zero k).mp he))
    have hm : 0<(m:ℝ) := by exact_mod_cast (NeZero.pos m)
    have ha : 0<Real.pi*(k.val:ℝ)/(m:ℝ) := by positivity
    have hb : Real.pi*(k.val:ℝ)/(m:ℝ)<Real.pi := by
      apply (div_lt_iff₀ hm).mpr
      exact mul_lt_mul_of_pos_left (by exact_mod_cast k.val_lt) Real.pi_pos
    have hs := Real.sin_pos_of_pos_of_lt_pi ha hb
    have hp : 0<cycleFrequencyValue m k.val := by unfold cycleFrequencyValue;positivity
    exact (ne_of_gt hp) hz
  · intro hk
    subst k
    simp [cycleFrequencyValue]

lemma cycle_zero_count_one (m : ℕ) [NeZero m] :
    (univ.filter (fun k : ZMod m => (cycleLaplacian_posSemidef m).isHermitian.eigenvalues k=0)).card=1 := by
  classical
  have hh := congrArg (fun s : Multiset ℝ => (s.filter (fun x => x=0)).card) (cycle_eigenvalue_multiset m)
  simp only [Multiset.filter_map,Multiset.card_map] at hh
  have he : (univ.filter (fun k : ZMod m => cycleFrequencyValue m k.val=0)).card=
      (univ.filter (fun k : ZMod m => (cycleLaplacian_posSemidef m).isHermitian.eigenvalues k=0)).card := hh
  rw [←he]
  simp only [cycle_frequency_zero_iff,filter_eq',mem_univ,ite_true,card_singleton]

lemma matrix_low_count_eq_positive_add_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (u : ℝ) (hu : 0≤u) :
    (univ.filter (fun i : n => hA.isHermitian.eigenvalues i≤u)).card=
      positiveMatrixEigenvalueCount hA.isHermitian u+
      (univ.filter (fun i : n => hA.isHermitian.eigenvalues i=0)).card := by
  classical
  let p : Finset n := univ.filter (fun i => 0<hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i≤u)
  let z : Finset n := univ.filter (fun i => hA.isHermitian.eigenvalues i=0)
  have he : univ.filter (fun i : n => hA.isHermitian.eigenvalues i≤u)=p∪z := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_union,p,z]
    have hi := hA.eigenvalues_nonneg i
    constructor
    · intro h
      by_cases hz : hA.isHermitian.eigenvalues i=0
      · exact Or.inr hz
      · exact Or.inl ⟨lt_of_le_of_ne hi (Ne.symm hz),h⟩
    · rintro (⟨_,h⟩|h)
      · exact h
      · simpa only [h] using hu
  have hd : Disjoint p z := by
    apply Finset.disjoint_left.mpr
    intro i hi hz
    have hp := (mem_filter.mp hi).2.1
    have he := (mem_filter.mp hz).2
    exact (ne_of_gt hp) he
  rw [he,card_union_of_disjoint hd]
  rfl

end WP.V5.CoefficientsVolume.GraphCycleLowCount
