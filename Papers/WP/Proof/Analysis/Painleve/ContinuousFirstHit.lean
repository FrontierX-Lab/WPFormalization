import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set

/-- A real continuous trajectory starting strictly below a level has an actual
first level crossing whenever that level is reached or exceeded. -/
theorem exists_first_hit {f : ℝ → ℝ} {T A : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (h₀ : f 0<A)
    (hhit : ∃ t∈Icc 0 T, A≤f t) :
    ∃ τ∈Ioc 0 T, f τ=A ∧ ∀ t∈Ico 0 τ, f t<A := by
  obtain ⟨b,hb,hbA⟩ := hhit
  have hsub : Icc (0 : ℝ) b ⊆ Icc 0 T := Icc_subset_Icc le_rfl hb.2
  obtain ⟨c,hc,hcA⟩ := intermediate_value_Icc hb.1 (hf.mono hsub) ⟨h₀.le,hbA⟩
  let S := Icc (0 : ℝ) T ∩ f ⁻¹' {A}
  have hclosed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨τ,hτS,hmin⟩ := hcompact.exists_isLeast ⟨c,hsub hc,hcA⟩
  have hτ : τ∈Icc (0 : ℝ) T := hτS.1
  have hτA : f τ=A := hτS.2
  have hτpos : 0<τ := lt_of_le_of_ne hτ.1 (by intro h; subst τ; linarith)
  refine ⟨τ,⟨hτpos,hτ.2⟩,hτA,?_⟩
  intro t ht
  by_contra hnot
  have hAt : A≤f t := le_of_not_gt hnot
  have hsubt : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl (ht.2.le.trans hτ.2)
  obtain ⟨c,hc,hcA⟩ := intermediate_value_Icc ht.1 (hf.mono hsubt) ⟨h₀.le,hAt⟩
  have := hmin (show c∈S from ⟨hsubt hc,hcA⟩)
  linarith [hc.2,ht.2]

end WP.Analysis.PainleveCutoff
