import Papers.WP.Proof.Spectral.Huang.Records.RecordBudgets

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

abbrev SmallBlock {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R) :=
  {B:p.Block // B≠c.val.star}
abbrev SmallComponent {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R) := Option (SmallBlock c)

def componentGenus {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R) : SmallComponent c→ℕ
  | none => h
  | some B => c.val.genus B.val

def componentMarked {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R) : SmallComponent c→ℕ
  | none => a+k
  | some B => c.val.cusps B.val+B.val.val.card

def componentLengths {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R) (x:Fin k→ℝ) :
    (i:SmallComponent c)→Fin (componentMarked c i)→ℝ
  | none => carrierBoundaryLengths a x
  | some B => carrierBoundaryLengths (c.val.cusps B.val) (blockLengths B.val x)

lemma component_stable {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R)
    (hst:3 ≤ 2*h+a+k) : ∀i:SmallComponent c,Stable (componentGenus c i) (componentMarked c i) := by
  intro i
  cases i with
  | none => change Stable h (a+k);unfold Stable;omega
  | some B =>
    have hs := c.property.2.2.1 B.val B.property
    change Stable (c.val.genus B.val) (c.val.cusps B.val+B.val.val.card)
    unfold Stable
    omega

lemma component_card {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R) :
    Fintype.card (SmallComponent c)=p.blocks.card := by
  classical
  have hs : Fintype.card (SmallBlock c)=p.blocks.card-1 := by
    have he : (univ:Finset p.Block).filter (fun B=>B≠c.val.star)=univ.erase c.val.star := by ext B;simp
    rw [Fintype.card_subtype,he,card_erase_of_mem (mem_univ c.val.star),card_univ,Fintype.card_coe]
  rw [Fintype.card_option,hs]
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  omega

lemma component_index_budget {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R)
    (hst:3 ≤ 2*h+a+k) :
    (∑i:SmallComponent c,(2*componentGenus c i+componentMarked c i-3))+p.blocks.card=c.val.deficit h a := by
  classical
  rw [Fintype.sum_option]
  simp only [componentGenus,componentMarked,←Nat.add_assoc]
  change (2*h+a+k-3)+(∑B:SmallBlock c,(2*c.val.genus B.val+c.val.cusps B.val+B.val.val.card-3))+
    p.blocks.card=c.val.deficit h a
  have hs : (∑B∈univ.erase c.val.star,(2*c.val.genus B+c.val.cusps B+B.val.card-3)) =
      ∑B:SmallBlock c,(2*c.val.genus B.val+c.val.cusps B.val+B.val.val.card-3) :=
    sum_subtype (p:=fun B:p.Block=>B≠c.val.star) (univ.erase c.val.star)
    (fun B=>by simp) (fun B=>2*c.val.genus B+c.val.cusps B+B.val.card-3)
  rw [←hs]
  have hd := record_deficit_add c hst
  unfold carrierComplexity at hd
  omega

lemma component_lengths_nonneg {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R)
    (x:Fin k→ℝ) (hx:∀j,0 ≤ x j) : ∀i j,0 ≤ componentLengths c x i j := by
  intro i j
  cases i with
  | none =>
    refine Fin.addCases ?_ ?_ j
    · intro z;simp [componentLengths,carrierBoundaryLengths]
    · intro z;simpa [componentLengths,carrierBoundaryLengths] using hx z
  | some B =>
    refine Fin.addCases ?_ ?_ j
    · intro z;simp [componentLengths,carrierBoundaryLengths]
    · intro z;simpa [componentLengths,carrierBoundaryLengths,blockLengths] using hx (B.val.val.orderEmbOfFin rfl z)

lemma sum_carrier_lengths {ℓ:ℕ} (z:ℕ) (x:Fin ℓ→ℝ) :
    (∑j:Fin (z+ℓ),carrierBoundaryLengths z x j)=∑j,x j := by
  rw [Fin.sum_univ_add]
  simp [carrierBoundaryLengths]

lemma component_boundary_sum {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R)
    (x:Fin k→ℝ) :
    (∑i:SmallComponent c,∑j,componentLengths c x i j)=
      (∑j,x j)+(∑B∈univ.erase c.val.star,∑j∈B.val,x j) := by
  classical
  rw [Fintype.sum_option]
  have hnone : (∑j,componentLengths c x none j)=∑j,x j := by
    exact sum_carrier_lengths a x
  rw [hnone]
  congr 1
  have hs : (∑B∈univ.erase c.val.star,∑j∈B.val,x j) =
      ∑B:SmallBlock c,∑j∈B.val.val,x j :=
    sum_subtype (p:=fun B:p.Block=>B≠c.val.star) (univ.erase c.val.star)
    (fun B=>by simp) (fun B=>∑j∈B.val,x j)
  rw [hs]
  apply sum_congr rfl
  intro B hB
  change (∑j:Fin (c.val.cusps B.val+B.val.val.card),
    carrierBoundaryLengths (c.val.cusps B.val) (blockLengths B.val x) j)=∑j∈B.val.val,x j
  rw [sum_carrier_lengths]
  exact sum_enumerated_slots B.val.val x

lemma component_length_exponent {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R)
    (x:Fin k→ℝ) (hx:∀j,0 ≤ x j) :
    (∑i:SmallComponent c,∑j,componentLengths c x i j)/2 ≤
      (∑j,x j)-(∑j∈c.val.star.val,x j)/2 := by
  classical
  rw [component_boundary_sum]
  have hs := external_boundary_sum_le p x hx
  have he := sum_erase_add univ (fun B:p.Block=>∑j∈B.val,x j) (mem_univ c.val.star)
  linarith

lemma component_volume_product {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (c:RetainedRecord p h a R) (x:Fin k→ℝ) :
    (∏i:SmallComponent c,wpVolume G (componentGenus c i) (componentMarked c i) (componentLengths c x i)) =
      wpVolume G h (a+k) (carrierBoundaryLengths a x)*(∏B∈univ.erase c.val.star,smallVolume G c B x) := by
  classical
  rw [Fintype.prod_option]
  congr 1
  exact (prod_subtype (p:=fun B:p.Block=>B≠c.val.star) (univ.erase c.val.star)
    (fun B=>by simp) (fun B=>smallVolume G c B x)).symm

end WP.V5.Spectral.RetainedProof
