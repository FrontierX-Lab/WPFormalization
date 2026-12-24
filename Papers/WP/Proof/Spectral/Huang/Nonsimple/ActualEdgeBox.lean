import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open Finset Set MeasureTheory

lemma actual_edge_card_le {k:ℕ}(p:CarrierPattern k) : Fintype.card p.Edge ≤ k := by
  simpa only [CarrierPattern.Edge,CarrierPattern.Pair,Fintype.card_sum,Fintype.card_coe] using p.edge_count_le

/-- Every actual edge has an actual boundary slot; self-pairs are represented
once in the edge type and twice only in the slot-length sum. -/
lemma slotLengths_surjective_values {k:ℕ}(p:CarrierPattern k)(y:p.Edge→ℝ)(e:p.Edge) :
    ∃i:Fin k,p.slotLengths y i=y e := by
  cases e with
  | inl A =>
    have hi : p.pairRepresentative A ∈ A.val := by
      unfold CarrierPattern.pairRepresentative
      exact min'_mem _ _
    refine ⟨p.pairRepresentative A,?_⟩
    unfold CarrierPattern.slotLengths
    rw [p.edgeOfSlot_pair A hi]
  | inr i =>
    refine ⟨i.val,?_⟩
    unfold CarrierPattern.slotLengths
    rw [p.edgeOfSlot_unpaired i]

def edgeSupport {k:ℕ}(p:CarrierPattern k)(T:ℝ) : Set (p.Edge→ℝ) :=
  {y | (∀e,0<y e) ∧ (∑i,p.slotLengths y i) ≤ 2*T}

def edgeBox {k:ℕ}(p:CarrierPattern k)(T:ℝ) : Set (p.Edge→ℝ) :=
  univ.pi (fun _=>Icc (0:ℝ) (2*T))

lemma edgeSupport_subset_box {k:ℕ}(p:CarrierPattern k)(T:ℝ) :
    edgeSupport p T ⊆ edgeBox p T := by
  intro y hy e he
  obtain ⟨i,hi⟩ := slotLengths_surjective_values p y e
  have hx : ∀j,0 ≤ p.slotLengths y j := fun j => (hy.1 _).le
  have hb := (single_le_sum (fun j _=>hx j) (Finset.mem_univ i)).trans hy.2
  exact ⟨(hy.1 e).le,by rwa [hi] at hb⟩

lemma edgeBox_volume {k:ℕ}(p:CarrierPattern k)(T:ℝ) :
    volume (edgeBox p T)=(ENNReal.ofReal (2*T))^(Fintype.card p.Edge) := by
  unfold edgeBox
  rw [volume_pi_pi]
  simp only [Real.volume_Icc,sub_zero,prod_const,card_univ]

lemma edgeSupport_measurable {k:ℕ}(p:CarrierPattern k)(T:ℝ) : MeasurableSet (edgeSupport p T) := by
  have hp : MeasurableSet {y:p.Edge→ℝ | ∀e,0<y e} := by
    have he : {y:p.Edge→ℝ | ∀e,0<y e}=⋂e:p.Edge,{y:p.Edge→ℝ | (0:ℝ)<y e} := by ext y;simp
    rw [he]
    exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (measurable_pi_apply e)
  have hs : Continuous (fun y:p.Edge→ℝ => ∑i,p.slotLengths y i) :=
    continuous_finsetSum Finset.univ (fun i hi => (continuous_apply i).comp p.slotLengths_continuous)
  exact hp.inter (hs.measurable measurableSet_Iic)

end WP.V5.Spectral.RetainedProof
