import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.ScalePowers
import Papers.WP.Proof.Spectral.V5CarrierBookkeepingStatements

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SublinearEnvelope
open Set Finset WP.V5.Stage1.StableEnvelope
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

/-- Only the original finite genus, cusp and slot conservation data are used.
The stable complexity sum is the literal H, not an arbitrary model exponent. -/
theorem allocation_scalar_budgets (D : ComplementaryAllocation) :
    1 ≤ D.carrierComplexity.toNat ∧
    ((D.carrierComplexity.toNat : ℝ)+2 =
      2*(D.carrierGenus : ℝ)+D.carrierCusps+D.slots) ∧
    ((∑ i ∈ D.stableVertices, (D.genus i : ℝ)) =
      (D.g : ℝ)-D.carrierGenus-D.slots+D.selfPairs+D.blocks) ∧
    (2*(D.g : ℝ)-2*D.carrierGenus-D.slots ≤
      ∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℝ)) ∧
    ((∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℝ)) ≤
      2*(D.g : ℝ)-2*D.carrierGenus-D.slots+D.blocks) ∧
    (1 ≤ ∑ i ∈ D.stableVertices, (D.degree i : ℝ)) ∧
    ((∑ i ∈ D.stableVertices, (D.degree i : ℝ)) ≤ D.slots) ∧
    ((D.blocks : ℝ)+2*D.selfPairs ≤ D.slots) ∧
    (∀ i ∈ D.stableVertices, Stable (D.genus i) (D.degree i) ∧
      1 ≤ complexity (D.genus i) (D.degree i)) := by
  classical
  have hmem (i : Fin D.blocks) : i ∈ D.stableVertices ↔ 1 ≤ D.topologicalIndex i := by
    simp [stableVertices]
  have hroot : D.root ∈ D.stableVertices := (hmem D.root).mpr D.root_stable_before_cusps
  have hstable (i : Fin D.blocks) (hi : i ∈ D.stableVertices) :
      Stable (D.genus i) (D.degree i) ∧ 1 ≤ complexity (D.genus i) (D.degree i) := by
    have hh := (hmem i).mp hi
    unfold topologicalIndex at hh
    unfold Stable complexity
    omega
  have hcomp (i : Fin D.blocks) (hi : i ∈ D.stableVertices) :
      (complexity (D.genus i) (D.degree i) : ℤ) = D.topologicalIndex i := by
    have hh := (hmem i).mp hi
    unfold topologicalIndex complexity at *
    omega
  have hfilter (s : Finset (Fin D.blocks)) (f : Fin D.blocks → ℤ) :
      (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by simp
  have hgpoint (i : Fin D.blocks) :
      (if i ∈ D.stableVertices then (D.genus i : ℤ) else 0) = D.genus i := by
    by_cases hi : i ∈ D.stableVertices
    · simp only [hi,ite_true]
    · have hn := mt (hmem i).mpr hi
      have hd := D.degree_pos i
      have hg0 : D.genus i=0 := by unfold topologicalIndex at hn;omega
      simp [hi,hg0]
  have hgsum : (∑ i ∈ D.stableVertices, (D.genus i : ℤ)) = ∑ i, (D.genus i : ℤ) := by
    rw [←hfilter D.stableVertices]
    exact sum_congr rfl (fun i _ => hgpoint i)
  have htrunc (i : Fin D.blocks) :
      D.topologicalIndex i ≤ (if i ∈ D.stableVertices then
        (complexity (D.genus i) (D.degree i) : ℤ) else 0) ∧
      (if i ∈ D.stableVertices then (complexity (D.genus i) (D.degree i) : ℤ) else 0) ≤
        D.topologicalIndex i+1 := by
    by_cases hi : i ∈ D.stableVertices
    · simp only [hi,ite_true,hcomp i hi]
      omega
    · have hn := mt (hmem i).mpr hi
      have hd := D.degree_pos i
      simp only [hi,ite_false]
      unfold topologicalIndex at hn ⊢
      omega
  have hsumZ : (∑ i, D.topologicalIndex i) =
      2*(D.g : ℤ)-2*D.carrierGenus-D.slots := by
    have hslot : (∑ i, (D.degree i : ℤ))+2*D.selfPairs=D.slots := by
      exact_mod_cast D.slot_budget
    simp only [topologicalIndex,sum_add_distrib,sum_sub_distrib,←mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [D.genus_budget]
    omega
  have hlow := sum_le_sum (s := (univ : Finset (Fin D.blocks))) (fun i _ => (htrunc i).1)
  have hupp := sum_le_sum (s := (univ : Finset (Fin D.blocks))) (fun i _ => (htrunc i).2)
  rw [hfilter,hsumZ] at hlow
  rw [hfilter] at hupp
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hsumZ] at hupp
  have hdegree : (∑ i ∈ D.stableVertices, (D.degree i : ℝ)) ≤ ∑ i, (D.degree i : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hslotR : (∑ i, (D.degree i : ℝ))+2*D.selfPairs=D.slots := by
    exact_mod_cast D.slot_budget
  have hblocks : D.blocks ≤ ∑ i, D.degree i := by
    calc
      D.blocks = ∑ _i : Fin D.blocks, 1 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => D.degree_pos i)
  have hblocksR : (D.blocks : ℝ) ≤ ∑ i, (D.degree i : ℝ) := by exact_mod_cast hblocks
  have hrootDegree : (1 : ℝ) ≤ D.degree D.root := by exact_mod_cast D.degree_pos D.root
  have hrootSum : (D.degree D.root : ℝ) ≤ ∑ i ∈ D.stableVertices, (D.degree i : ℝ) :=
    single_le_sum (f := fun i : Fin D.blocks => (D.degree i : ℝ)) (fun _ _ => by positivity) hroot
  have hm : (1 : ℤ) ≤ D.carrierComplexity := D.carrier_stable
  have hmN : 1 ≤ D.carrierComplexity.toNat := by omega
  have hmEq : (D.carrierComplexity.toNat : ℤ)+2 =
      2*(D.carrierGenus : ℤ)+D.carrierCusps+D.slots := by
    unfold carrierComplexity at *
    omega
  refine ⟨hmN,?_,?_,?_,?_,hrootDegree.trans hrootSum,?_,?_,hstable⟩
  · exact_mod_cast hmEq
  · have hh := hgsum.trans D.genus_budget
    exact_mod_cast hh
  · exact_mod_cast hlow
  · exact_mod_cast hupp
  · have hsp : (0 : ℝ) ≤ D.selfPairs := by positivity
    linarith
  · linarith

lemma stable_complexity_sum_eq_H (D : ComplementaryAllocation) :
    (∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℤ)) = D.H := by
  apply sum_congr rfl
  intro i hi
  have hh : 1 ≤ D.topologicalIndex i := by simpa [stableVertices] using hi
  unfold complexity topologicalIndex at *
  omega

end WP.V5.Stage1.SublinearEnvelope
