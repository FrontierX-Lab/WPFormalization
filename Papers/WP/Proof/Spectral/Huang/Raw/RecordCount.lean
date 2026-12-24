import Papers.WP.Proof.Spectral.Huang.Raw.DeficitBookkeeping
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP Finset
attribute [local instance] Classical.propDecidable

lemma functions_eq_of_sum_and_off {ι : Type*} [Fintype ι] (f h : ι → ℕ) (s : ι)
    (he : ∑i,f i = ∑i,h i) (hoff : ∀ i, i ≠ s → f i=h i) : f=h := by
  classical
  funext i
  by_cases hi : i=s
  · subst i
    have hsum : (∑i∈univ.erase s,f i) = ∑i∈univ.erase s,h i :=
      sum_congr rfl (fun i hi => hoff i (mem_erase.mp hi).1)
    have hf := sum_erase_add univ f (mem_univ s)
    have hh := sum_erase_add univ h (mem_univ s)
    omega
  · exact hoff i hi

abbrev DeficitAllocation {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ d : ℕ) :=
  {q : ComplementaryAllocation p g n h₀ a₀ // q.deficit=d}

instance {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ d : ℕ) :
    Fintype (DeficitAllocation p g n h₀ a₀ d) := Fintype.ofFinite _

def recordCode {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ d : ℕ}
    (hg : 2 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) (q : DeficitAllocation p g n h₀ a₀ d) :
    p.Block × (p.Block → Fin (d+3)) × (p.Block → Fin (d+3)) :=
  ⟨largestBlock q.val,
    fun C => if hC : C=largestBlock q.val then 0 else
      ⟨q.val.genus C, by simpa only [q.property] using (small_parameters_bound q.val hg hst C hC).1⟩,
    fun C => if hC : C=largestBlock q.val then 0 else
      ⟨q.val.cusps C, by simpa only [q.property] using (small_parameters_bound q.val hg hst C hC).2⟩⟩

lemma recordCode_injective {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ d : ℕ}
    (hg : 2 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) :
    Function.Injective (recordCode (p:=p) (n:=n) (d:=d) hg hst) := by
  intro q r he
  have hstar : largestBlock q.val=largestBlock r.val := congrArg Prod.fst he
  have hgen (C : p.Block) (hC : C ≠ largestBlock q.val) : q.val.genus C=r.val.genus C := by
    have hCr : C ≠ largestBlock r.val := by rwa [←hstar]
    have hh := congrArg (fun z => (z.2.1 C).val) he
    simpa only [recordCode,dite_eq_right hC,dite_eq_right hCr] using hh
  have hcusp (C : p.Block) (hC : C ≠ largestBlock q.val) : q.val.cusps C=r.val.cusps C := by
    have hCr : C ≠ largestBlock r.val := by rwa [←hstar]
    have hh := congrArg (fun z => (z.2.2 C).val) he
    simpa only [recordCode,dite_eq_right hC,dite_eq_right hCr] using hh
  have hgq := q.val.property.2.1
  have hgr := r.val.property.2.1
  change (∑C:p.Block,q.val.genus C)+h₀+k=g+p.pairs.card+p.blocks.card at hgq
  change (∑C:p.Block,r.val.genus C)+h₀+k=g+p.pairs.card+p.blocks.card at hgr
  have haq := q.val.property.1
  have har := r.val.property.1
  change (∑C:p.Block,q.val.cusps C)+a₀=n at haq
  change (∑C:p.Block,r.val.cusps C)+a₀=n at har
  have hge := functions_eq_of_sum_and_off q.val.genus r.val.genus (largestBlock q.val) (by omega) hgen
  have hae := functions_eq_of_sum_and_off q.val.cusps r.val.cusps (largestBlock q.val) (by omega) hcusp
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hge hae

/-- With the distinguished largest block removed, the actual fixed-deficit
records are bounded by b(d+3)^(2(b−1)), as used in (J.31). -/
theorem deficit_allocation_count_exact {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ d : ℕ)
    (hg : 2 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) :
    Fintype.card (DeficitAllocation p g n h₀ a₀ d) ≤ p.blocks.card*(d+3)^(2*(p.blocks.card-1)) := by
  classical
  let Rest (B : p.Block) := {C : p.Block // C ≠ B}
  let Code (B : p.Block) := (Rest B → Fin (d+3)) × (Rest B → Fin (d+3))
  let compress (q : DeficitAllocation p g n h₀ a₀ d) : Σ B : p.Block, Code B :=
    let a := recordCode hg hst q
    ⟨a.1, (fun C => a.2.1 C.val), fun C => a.2.2 C.val⟩
  let restore (a : Σ B : p.Block, Code B) : p.Block × (p.Block → Fin (d+3)) × (p.Block → Fin (d+3)) :=
    ⟨a.1, (fun C => if h : C ≠ a.1 then a.2.1 ⟨C,h⟩ else 0),
      fun C => if h : C ≠ a.1 then a.2.2 ⟨C,h⟩ else 0⟩
  have hRestore (q : DeficitAllocation p g n h₀ a₀ d) : restore (compress q) = recordCode hg hst q := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> funext C <;>
        by_cases h : C = largestBlock q.val <;> simp [restore,compress,recordCode,h]
  have hinj : Function.Injective compress := by
    intro q r he
    apply recordCode_injective hg hst
    rw [← hRestore q, ← hRestore r, he]
  have hRest (B : p.Block) : Fintype.card (Rest B) = p.blocks.card-1 := by
    have hB : Fintype.card {C : p.Block // C=B} = 1 := by
      have hs : univ.filter (fun C : p.Block => C=B) = {B} := by ext C; simp
      rw [Fintype.card_subtype, hs, card_singleton]
    dsimp only [Rest]
    rw [Fintype.card_subtype_compl (fun C : p.Block => C=B), hB, Fintype.card_coe]
  have hCode (B : p.Block) : Fintype.card (Code B) = (d+3)^(2*(p.blocks.card-1)) := by
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hRest, Nat.two_mul, pow_add]
  have h := Fintype.card_le_of_injective compress hinj
  rwa [Fintype.card_sigma, Finset.sum_congr rfl (fun B _ => hCode B), sum_const,
    card_univ,Fintype.card_coe,nsmul_eq_mul] at h

/-- Source record-count majorant with exactly the power needed by x_d. -/
theorem deficit_allocation_count {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ d : ℕ)
    (hg : 2 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) :
    Fintype.card (DeficitAllocation p g n h₀ a₀ d) ≤ p.blocks.card*(d+3)^(2*p.blocks.card) := by
  have h := Fintype.card_le_of_injective (recordCode (p:=p) (n:=n) (d:=d) hg hst)
    (recordCode_injective (n:=n) hg hst)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  simpa only [Nat.two_mul,pow_add,mul_assoc] using h

end WP.V5.Spectral.RawFollowup
