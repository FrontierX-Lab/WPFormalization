import Papers.WP.Proof.Weighted.V5Foundations.SeparatingEnvelope.ActualNodeSupremumDefinitions
import Papers.WP.Proof.Weighted.PartitionProfile
/-! The actual finite supremum: positivity, clipping bound, true empty
zero-genus support, and the exact swap of the two components. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsSeparatingEnvelopeProof
open WP WP.V5.Task2.Foundations Set

/-- The same literal finite objective, with the two selected lists explicit. -/
def pairWeightSup (c:ℝ) (parent:List ℕ) (g1 g2:ℕ) (e1 e2:List ℕ) : ℝ := by
  classical
  let B1 := dimension g1 (e1.length+1)
  let B2 := dimension g2 (e2.length+1)
  let S := ((Finset.range (B1+1)).product (Finset.range (B2+1))).filter
    (fun uv => uv.1+e1.sum ≤ B1 ∧ uv.2+e2.sum ≤ B2)
  exact sSup ((fun uv:ℕ×ℕ => clippedWeight c (uv.1::e1)*clippedWeight c (uv.2::e2)/clippedWeight c parent) '' (S:Set (ℕ×ℕ)))

lemma separatingNodeWeightSup_pair (c:ℝ) (g pivot:ℕ) (d:List ℕ) (i:ℕ) (I:Finset ℕ) :
    separatingNodeWeightSup c g pivot d i I = pairWeightSup c (pivot::d) i (g-i)
      (selectedNat d I) (selectedNat d ((Finset.range d.length)\I)) := rfl

lemma finite_real_sup_le {α:Type*} (S:Finset α) (w:α→ℝ) (B:ℝ) (hB:0 ≤ B)
    (hw:∀a∈S,w a ≤ B) : sSup (w '' (S:Set α)) ≤ B := by
  classical
  by_cases hS:S.Nonempty
  · apply csSup_le (hS.to_set.image w)
    rintro x ⟨a,ha,rfl⟩
    exact hw a ha
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simpa only [he,Finset.coe_empty,Set.image_empty,Real.sSup_empty] using hB

lemma pairWeightSup_nonneg (c:ℝ) (parent:List ℕ) (g1 g2:ℕ) (e1 e2:List ℕ) :
    0 ≤ pairWeightSup c parent g1 g2 e1 e2 := by
  unfold pairWeightSup
  dsimp only
  apply Real.sSup_nonneg
  rintro x ⟨uv,_,rfl⟩
  exact div_nonneg (mul_nonneg (clippedWeight_pos c _).le (clippedWeight_pos c _).le) (clippedWeight_pos c _).le

lemma pairWeightSup_swap (c:ℝ) (parent:List ℕ) (g1 g2:ℕ) (e1 e2:List ℕ) :
    pairWeightSup c parent g2 g1 e2 e1 = pairWeightSup c parent g1 g2 e1 e2 := by
  classical
  unfold pairWeightSup
  dsimp only
  apply congrArg sSup
  ext x
  simp only [Set.mem_image,Finset.mem_coe,Finset.mem_filter]
  constructor <;> rintro ⟨uv,⟨h1,h2⟩,he⟩
  · refine ⟨uv.swap,⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2,(Finset.mem_product.mp h1).1⟩,h2.2,h2.1⟩,?_⟩
    simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm] using he
  · refine ⟨uv.swap,⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2,(Finset.mem_product.mp h1).1⟩,h2.2,h2.1⟩,?_⟩
    simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm] using he

lemma pairWeightSup_zero_left (c:ℝ) (parent:List ℕ) (g2:ℕ) (e1 e2:List ℕ)
    (hs:Stable 0 (e1.length+1)) (hi:inactive e1 < 2) : pairWeightSup c parent 0 g2 e1 e2=0 := by
  classical
  unfold pairWeightSup
  dsimp only
  have he : (((Finset.range (dimension 0 (e1.length+1)+1)).product
      (Finset.range (dimension g2 (e2.length+1)+1))).filter
      (fun uv:ℕ×ℕ => uv.1+e1.sum ≤ dimension 0 (e1.length+1) ∧ uv.2+e2.sum ≤ dimension g2 (e2.length+1)))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro uv huv
    have hd := (Finset.mem_filter.mp huv).2.1
    have hz := genus_zero_inactive_surplus uv.1 e1 hd hs
    omega
  simp only [he,Finset.coe_empty,Set.image_empty,Real.sSup_empty]

lemma actual_node_sup_profile (c:ℝ) (hc:0 < c) :
    ∃ C:ℝ,0 < C ∧ ∀ g≥2,∀ pivot:ℕ,∀ d:List ℕ,∀ I⊆Finset.range d.length,∀ i:ℕ,
      separatingNodeWeightSup c g pivot d i I ≤
        C*((I.card:ℝ)+2)*Real.sqrt (complexity g (d.length+1))/
          Real.sqrt ((inactive d).choose (inactive (selectedNat d I))) := by
  obtain ⟨C,hC,hprofile⟩ := clippedWeight_partition_profile c hc
  refine ⟨C,hC,?_⟩
  intro g hg pivot d I hI i
  unfold separatingNodeWeightSup
  dsimp only
  apply finite_real_sup_le _ _ _ (by positivity)
  intro uv _
  exact hprofile g hg pivot d I hI uv.1 uv.2

end WP.V5.FoundationsSeparatingEnvelopeProof
