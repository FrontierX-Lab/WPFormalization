import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Filter
namespace WP.V5.CuspDominatedNS

/-- A natural-valued sequence either has a genuine constant cofinal
subsequence, or tends to infinity. Used only inside the subsequence test. -/
theorem constant_subsequence_or_tendsto (g:ℕ→ℕ):
 (∃c:ℕ,∃phi:ℕ→ℕ,Tendsto phi atTop atTop ∧∀i,g (phi i)=c) ∨Tendsto g atTop atTop:=by
 classical
 by_cases h:∃c:ℕ,∃ᶠi in atTop,g i=c
 · obtain ⟨c,hc⟩:=h
   obtain ⟨phi,hphi,hall⟩:=exists_seq_forall_of_frequently hc
   exact Or.inl ⟨c,phi,hphi,hall⟩
 · right
   apply tendsto_atTop.mpr
   intro b
   have hex(c:ℕ):∀ᶠi in atTop,g i≠c:=not_frequently.mp (fun hc=>h ⟨c,hc⟩)
   have hAll:∀ᶠi in atTop,∀c:Fin b,g i≠c.val:=eventually_all.mpr (fun c=>hex c.val)
   filter_upwards [hAll] with i hi
   by_contra hn
   exact hi ⟨g i,by omega⟩ rfl

end WP.V5.CuspDominatedNS
