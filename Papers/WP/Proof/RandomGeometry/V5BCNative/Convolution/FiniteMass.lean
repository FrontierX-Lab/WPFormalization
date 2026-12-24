import Papers.WP.Proof.RandomGeometry.V5BCNative.Convolution.RootBridge

/-! Finite scalar identities for the convolution DEFINED by actual child Pi
arrays. These are proved consequences, not replacement recursion axioms. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Convolution
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope

theorem convolutionMass_succ_sum (K n : ℕ) :
    convolutionMass (K+1) n = ∑ m ∈ Finset.range (n+1),
      ordinaryLeafMass m * convolutionMass K (n-m) := by
  classical
  rw [convolutionMass_succ_tsum]
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun m hm => by
    rw [if_neg (by intro h; exact hm (Finset.mem_range.mpr (by omega)))])]
  apply Finset.sum_congr rfl
  intro m hm
  rw [if_pos (by have := Finset.mem_range.mp hm; omega)]

open Classical in
theorem convolutionMass_zero (n : ℕ) : convolutionMass 0 n = if n=0 then 1 else 0 := by
  rw [convolutionMass,sizeConvolution_zero,Measure.dirac_apply' _ (measurableSet_singleton n)]
  by_cases h : n=0 <;> simp [h,eq_comm]

theorem convolutionMass_one (n : ℕ) : convolutionMass 1 n = ordinaryLeafMass n := by
  classical
  rw [show 1=0+1 by rfl,convolutionMass_succ_sum]
  calc
    _ = ordinaryLeafMass n * convolutionMass 0 (n-n) := by
      apply Finset.sum_eq_single n
      · intro m hm hne
        have hsub : n-m ≠ 0 := by have := Finset.mem_range.mp hm; omega
        rw [convolutionMass_zero,if_neg hsub,mul_zero]
      · intro h
        exact False.elim (h (by simp))
    _ = _ := by simp [convolutionMass_zero]

theorem arrayLeafCount_ge (K : ℕ) (c : Fin K → FiniteTree) : K ≤ arrayLeafCount K c := by
  calc
    K = ∑ _ : Fin K, (1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.succ_le_iff.mpr (c i).1.numLeaves_pos)

theorem convolutionMass_below_count (K n : ℕ) (hn : n<K) : convolutionMass K n = 0 := by
  have he : {c : Fin K → FiniteTree | arrayLeafCount K c = n} = ∅ := by
    ext c
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
    intro h
    have hc := arrayLeafCount_ge K c
    omega
  rw [convolutionMass,sizeConvolution,Measure.map_apply (measurable_arrayLeafCount K)
    (measurableSet_singleton n)]
  change (Measure.pi (fun _ : Fin K => ordinaryChildLaw)) {c | arrayLeafCount K c=n} = 0
  rw [he,measure_empty]

theorem convolutionMass_le_one [IsProbabilityMeasure ordinaryChildLaw] (K n : ℕ) :
    convolutionMass K n ≤ 1 := by
  exact (measure_mono (subset_univ {n})).trans_eq (measure_univ : sizeConvolution K univ=1)

theorem convolutionMass_ne_top [IsProbabilityMeasure ordinaryChildLaw] (K n : ℕ) :
    convolutionMass K n ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (convolutionMass_le_one K n) (by simp))

theorem convolutionRealMass_tsum [IsProbabilityMeasure ordinaryChildLaw] (K : ℕ) :
    ∑' n : ℕ, (convolutionMass K n).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (convolutionMass_ne_top K),convolutionMass_tsum,ENNReal.toReal_one]

end WP.V5.Brownian.BC.Convolution
