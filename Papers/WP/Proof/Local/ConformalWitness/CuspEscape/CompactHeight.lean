import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Actual compact preimages under a CLOSED embedded height strip. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.CuspEscape

/-- Closedness of the real embedding, not compactness of the infinite strip,
forces every compact target set to miss all sufficiently high actual points. -/
theorem closed_strip_escapes_compact {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (c : ℝ) (F : A × Ici c → X) (hF : IsClosedEmbedding F)
    (K : Set X) (hK : IsCompact K) :
    ∃ H : ℝ, c < H ∧ ∀ p : A × Ici c, H ≤ p.2.val → F p ∉ K := by
  have hpre : IsCompact (F ⁻¹' K) := hF.isCompact_preimage hK
  have hheight : IsCompact ((fun p : A × Ici c => p.2.val) '' (F ⁻¹' K)) :=
    hpre.image (continuous_subtype_val.comp continuous_snd)
  obtain ⟨M, hM⟩ := hheight.bddAbove
  refine ⟨max c M + 1, by linarith [le_max_left c M], ?_⟩
  intro p hp hpk
  have hbound : p.2.val ≤ M := hM ⟨p, hpk, rfl⟩
  linarith [le_max_right c M]

end WP.V5.Local.ConformalWitness.CuspEscape
