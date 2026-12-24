import Papers.WP.Proof.Spectral.Huang.Raw.CarrierPointwise
import Papers.WP.Proof.Spectral.Huang.Raw.RecordCount

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP Finset

lemma allocation_genus_le_N {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 3 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) (B : p.Block) : q.genus B ≤ ambientFactorialIndex g n := by
  have hN : 3 ≤ ambientFactorialIndex g n := by unfold ambientFactorialIndex; omega
  have hs := allocation_factorial_sum_le_N q (by omega) hst
  have hi : q.factorialIndex B ≤ ∑C:p.Block,q.factorialIndex C :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ B)
  have hRi : q.factorialIndex B ≤ ambientFactorialIndex g n := hi.trans hs
  have hc := q.property.2.2 B
  change 3 ≤ 2*q.genus B+q.cusps B+B.val.card at hc
  have hk : 1 ≤ B.val.card := (p.block_nonempty B).card_pos
  unfold ComplementaryAllocation.factorialIndex at hRi
  omega

def allocationCode {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (hg : 3 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) (q : ComplementaryAllocation p g n h₀ a₀) :
    (p.Block → Fin (ambientFactorialIndex g n+1)) ×
      (p.Block → Fin (ambientFactorialIndex g n+1)) :=
  ⟨fun C => ⟨q.genus C, Nat.lt_succ_of_le (allocation_genus_le_N q hg hst C)⟩,
    fun C => ⟨q.cusps C, Nat.lt_succ_of_le ((q.cusps_le C).trans (by
      unfold ambientFactorialIndex
      omega))⟩⟩

lemma allocationCode_injective {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (hg : 3 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) :
    Function.Injective (allocationCode (p:=p) (n:=n) hg hst) := by
  intro q r h
  apply Subtype.ext
  apply Prod.ext
  · funext C
    exact congrArg (fun z => (z.1 C).val) h
  · funext C
    exact congrArg (fun z => (z.2 C).val) h

theorem complementary_allocation_count {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ : ℕ)
    (hg : 3 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) :
    Fintype.card (ComplementaryAllocation p g n h₀ a₀) ≤
      (ambientFactorialIndex g n+1)^(2*p.blocks.card) := by
  have h := Fintype.card_le_of_injective (allocationCode (p:=p) (n:=n) hg hst)
    (allocationCode_injective (n:=n) hg hst)
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    Nat.two_mul,pow_add] using h

end WP.V5.Spectral.RawFollowup
