import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

noncomputable section
namespace WP.V5.Spectral.RecordsProof

/-- All nonnegative genus/cusp/boundary triples at the fixed source Euler
complexity, without any support cutoff or ambient cusp/genus restriction. -/
abbrev SourceCarrierType (m : ℕ) :=
  {q : ℕ × ℕ × ℕ // 1≤q.2.2 ∧ 2*q.1+q.2.1+q.2.2=m+2}

def sourceCarrierTypeCode {m : ℕ} (q : SourceCarrierType m) : Fin (m+2) × Fin (m+2) :=
  (⟨q.val.1,by have h:=q.property;omega⟩,⟨q.val.2.1,by have h:=q.property;omega⟩)

lemma sourceCarrierTypeCode_injective (m : ℕ) : Function.Injective (@sourceCarrierTypeCode m) := by
  intro q r hqr
  have hh : q.val.1=r.val.1 := congrArg (fun z : Fin (m+2) × Fin (m+2)=>(z.1:ℕ)) hqr
  have ha : q.val.2.1=r.val.2.1 := congrArg (fun z : Fin (m+2) × Fin (m+2)=>(z.2:ℕ)) hqr
  have hk : q.val.2.2=r.val.2.2 := by
    have hq:=q.property
    have hr:=r.property
    omega
  apply Subtype.ext
  exact Prod.ext hh (Prod.ext ha hk)

instance sourceCarrierTypeFintype (m : ℕ) : Fintype (SourceCarrierType m) :=
  Fintype.ofInjective sourceCarrierTypeCode (sourceCarrierTypeCode_injective m)

/-- Source(d)'s literal quadratic count on the whole set of carrier triples.
The cardinal does not count an independent boundary parameter: Euler fixes it. -/
theorem source_carrier_type_card (m : ℕ) :
    Fintype.card (SourceCarrierType m)≤(m+2)^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
    Fintype.card_le_of_injective sourceCarrierTypeCode (sourceCarrierTypeCode_injective m)

lemma source_carrier_boundary_count {m : ℕ} (q : SourceCarrierType m) : q.val.2.2≤m+2 := by
  have h:=q.property
  omega
end WP.V5.Spectral.RecordsProof
