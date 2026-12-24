import Papers.WP.Proof.Spectral.Huang.RecordCounting.RecordCoordinateBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

/-- With one giant block fixed, its two recorded coordinates are zero.
Only 2(b-1) independent finite coordinates remain. -/
lemma retained_record_star_fiber_card {k : ℕ} (p : CarrierPattern k) (h a R : ℕ) (S : p.Block) :
    Fintype.card {r : RetainedRecord p h a R // r.val.star=S} ≤
      (R+3)^(2*(p.blocks.card-1)) := by
  classical
  let e : {r : RetainedRecord p h a R // r.val.star=S} →
      (({B : p.Block // B≠S} → Fin (R+3)) × ({B : p.Block // B≠S} → Fin (R+3))) :=
    fun r => (fun B => r.val.val.2.1 B.val, fun B => r.val.val.2.2 B.val)
  have he : Function.Injective e := by
    intro r s hrs
    apply Subtype.ext
    apply retained_record_ext r.val s.val (r.property.trans s.property.symm)
    · intro B
      by_cases hB : B=S
      · subst B
        have hr0 : r.val.val.genus S=0 := (congrArg r.val.val.genus r.property).symm.trans r.val.property.1
        have hs0 : s.val.val.genus S=0 := (congrArg s.val.val.genus s.property).symm.trans s.val.property.1
        exact hr0.trans hs0.symm
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst hrs) ⟨B, hB⟩)
    · intro B
      by_cases hB : B=S
      · subst B
        have hr0 : r.val.val.cusps S=0 := (congrArg r.val.val.cusps r.property).symm.trans r.val.property.2.1
        have hs0 : s.val.val.cusps S=0 := (congrArg s.val.val.cusps s.property).symm.trans s.val.property.2.1
        exact hr0.trans hs0.symm
      · exact congrArg Fin.val (congrFun (congrArg Prod.snd hrs) ⟨B, hB⟩)
  have hoff : Fintype.card {B : p.Block // B≠S}=p.blocks.card-1 := by
    simpa only [Fintype.card_coe, Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun B : p.Block => B=S))
  calc
    _ ≤ Fintype.card (({B : p.Block // B≠S} → Fin (R+3)) ×
        ({B : p.Block // B≠S} → Fin (R+3))) := Fintype.card_le_of_injective e he
    _ = _ := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hoff]
      rw [← pow_add]
      congr 1
      omega

/-- Exact source recording-alphabet count, removing the two zero giant
coordinates instead of charging the older coarse exponent2b. -/
theorem retained_record_card_bound_exact {k : ℕ} (p : CarrierPattern k) (h a R : ℕ) :
    Fintype.card (RetainedRecord p h a R) ≤ p.blocks.card*(R+3)^(2*(p.blocks.card-1)) := by
  classical
  calc
    _ = Fintype.card (Σ S : p.Block, {r : RetainedRecord p h a R // r.val.star=S}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv (fun r : RetainedRecord p h a R => r.val.star))).symm
    _ = ∑ S : p.Block, Fintype.card {r : RetainedRecord p h a R // r.val.star=S} := Fintype.card_sigma
    _ ≤ ∑ _S : p.Block, (R+3)^(2*(p.blocks.card-1)) :=
      sum_le_sum (fun S _hS => retained_record_star_fiber_card p h a R S)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]

end WP.V5.Spectral.RetainedProof
