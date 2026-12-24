import Papers.WP.Proof.Local.SlotPatternQuotient.Incidence

/-! Full source-pattern partition of the ACTUAL complete physical labellings.
The global reindex includes every pattern; no orbit or fibre is selected away. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.SlotQuotient
open WP.External WP.V5.Local WP.V5.Local.CutSlot
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (he : HasExterior D c)

abbrev PatternFibre (p : SlotPattern k) :=
  {lab : Fin k≃CarrierSide D c // actualPattern D c he lab=p}

/-- Exact global source-pattern/physical-labelling reindex. -/
def allPatternsLabellingEquiv : (Σp:SlotPattern k,PatternFibre D c he p)≃(Fin k≃CarrierSide D c) where
  toFun:=fun t=>t.2.val
  invFun:=fun lab=>⟨actualPattern D c he lab,lab,rfl⟩
  left_inv:=by rintro ⟨p,lab,hp⟩;cases hp;rfl
  right_inv:=by intro lab;rfl

/-- The group fibre over p is the ACTUAL labelling fibre, not an assumed
multiplicity. In particular the p=p0 fibre is the full stabilizer. -/
def permutationFibreEquiv (lab : Fin k≃CarrierSide D c) (p : SlotPattern k) :
    {sigma : Equiv.Perm (Fin k) // sigma • actualPattern D c he lab=p}≃PatternFibre D c he p :=
  (permutationLabellingEquiv D c lab).subtypeEquiv (by
    intro sigma
    exact (actualPattern_relabel D c he sigma lab).symm ▸ Iff.rfl)

def stabilizerLabellingEquiv (lab : Fin k≃CarrierSide D c) :
    MulAction.stabilizer (Equiv.Perm (Fin k)) (actualPattern D c he lab)≃
      PatternFibre D c he (actualPattern D c he lab) :=
  permutationFibreEquiv D c he lab _

/-- FULL finite sum, including all labelled patterns and every compatible
physical labelling. There is no hand-added loop or exterior-block factor. -/
theorem sum_all_patterns {M : Type*} [AddCommMonoid M]
    (F : (Fin k≃CarrierSide D c)→M) :
    (∑p:SlotPattern k,∑lab:PatternFibre D c he p,F lab.val)=∑lab:Fin k≃CarrierSide D c,F lab := by
  calc
    _ = ∑t:Σp:SlotPattern k,PatternFibre D c he p,F t.2.val :=
      (Fintype.sum_sigma (fun t:Σp:SlotPattern k,PatternFibre D c he p=>F t.2.val)).symm
    _ = _ := Equiv.sum_comp (allPatternsLabellingEquiv D c he) F

theorem card_all_pattern_fibres (lab : Fin k≃CarrierSide D c) :
    (∑p:SlotPattern k,Fintype.card (PatternFibre D c he p))=Nat.factorial k := by
  rw [←Fintype.card_sigma,Fintype.card_congr (allPatternsLabellingEquiv D c he)]
  exact physical_labellings_card D c lab

/-- The k! normalization is proved from the complete actual labellings.
An invariant value of the SAME physical carrier is counted exactly once. -/
theorem normalized_sum_all_patterns (lab : Fin k≃CarrierSide D c) (v : ℝ) :
    ((Nat.factorial k:ℝ)⁻¹)*(∑p:SlotPattern k,∑_l:PatternFibre D c he p,v)=v := by
  rw [show (∑p:SlotPattern k,∑_l:PatternFibre D c he p,v)=∑_l:Fin k≃CarrierSide D c,v from
    sum_all_patterns D c he (fun _=>v)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,physical_labellings_card D c lab]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast (Nat.factorial_ne_zero k))]
end WP.V5.SlotQuotient
