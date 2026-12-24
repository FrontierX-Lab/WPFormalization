import Papers.WP.Proof.Probability.MarkedFirstClosedGraph
import Papers.WP.Proof.Probability.MarkedFirstUniqueness

noncomputable section
namespace WP.Probability
open MeasureTheory Set
open scoped _root_.Topology ENNReal NNReal Classical

def finiteFirstProjection (K : Set MarkedLengthSpace) (C : Set MarkedFirstState) :
    Set (PointMeasure MarkedLengthSpace) :=
  {ξ | ∃ p ∈ K, markedFirstEmbed p ∈ C ∧ IsFirstMarkedPoint ξ (markedFirstEmbed p)}

theorem isClosed_finiteFirstProjection {K : Set MarkedLengthSpace} (hK : IsCompact K)
    {C : Set MarkedFirstState} (hC : IsClosed C) : IsClosed (finiteFirstProjection K C) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : Set (PointMeasure MarkedLengthSpace × K) :=
    {z | markedFirstEmbed z.2.val ∈ C ∧ IsFirstMarkedPoint z.1 (markedFirstEmbed z.2.val)}
  have hR : IsClosed R := by
    exact (hC.preimage (markedFirstEmbed_continuous.comp (continuous_subtype_val.comp continuous_snd))).inter
      (isClosed_finiteFirstMarkedRelation.preimage
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have he : Prod.fst '' R = finiteFirstProjection K C := by
    ext ξ
    constructor
    · rintro ⟨⟨ζ, p⟩, hp, rfl⟩
      exact ⟨p.val, p.property, hp⟩
    · rintro ⟨p, hp, hC, hfirst⟩
      exact ⟨(ξ, ⟨p, hp⟩), ⟨hC, hfirst⟩, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace R hR

theorem finiteFirstProjection_subset_of_unique (K : Set MarkedLengthSpace)
    (C : Set MarkedFirstState) (ξ : PointMeasure MarkedLengthSpace) (p : MarkedFirstState)
    (hp : IsUniqueFirstMarkedPoint ξ p) (hξ : ξ ∈ finiteFirstProjection K C) : p ∈ C := by
  obtain ⟨q, _, hqC, hq⟩ := hξ
  rwa [isFirstMarkedPoint_eq_of_unique ξ p (markedFirstEmbed q) hp hq]

def markedFirstLengthCompact (T : ℝ≥0) (K : ℕ) : Set MarkedLengthSpace :=
  Iic T ×ˢ Iio K

def markedFirstStateCompact (T : ℝ≥0) (K : ℕ) : Set MarkedFirstState :=
  markedFirstEmbed '' markedFirstLengthCompact T K

theorem isCompact_markedFirstLengthCompact (T : ℝ≥0) (K : ℕ) :
    IsCompact (markedFirstLengthCompact T K) := by
  have hT : IsCompact (Iic T) := by
    have he : Iic T = Icc (0 : ℝ≥0) T := by ext x; simp
    rw [he]
    exact isCompact_Icc
  exact hT.prod (Set.finite_Iio K).isCompact

theorem isCompact_markedFirstStateCompact (T : ℝ≥0) (K : ℕ) :
    IsCompact (markedFirstStateCompact T K) :=
  (isCompact_markedFirstLengthCompact T K).image markedFirstEmbed_continuous

theorem mem_markedFirstStateCompact_iff (s : MarkedFirstState) (T : ℝ≥0) (K : ℕ) :
    s ∈ markedFirstStateCompact T K ↔ s.1 ≤ (T : ℝ≥0∞) ∧ s.2 < K := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨ENNReal.coe_le_coe.mpr hp.1, hp.2⟩
  · intro hs
    have hn : s.1 ≠ ∞ := (lt_of_le_of_lt hs.1 ENNReal.coe_lt_top).ne
    refine ⟨(s.1.toNNReal, s.2), ⟨?_, hs.2⟩, ?_⟩
    · exact ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hn) ▸ hs.1)
    · exact Prod.ext (ENNReal.coe_toNNReal hn) rfl

theorem markedFirstStateCompact_mono {T U : ℝ≥0} {K L : ℕ} (hT : T ≤ U) (hK : K ≤ L) :
    markedFirstStateCompact T K ⊆ markedFirstStateCompact U L := by
  intro p hp
  rw [mem_markedFirstStateCompact_iff] at hp ⊢
  exact ⟨hp.1.trans (ENNReal.coe_le_coe.mpr hT), hp.2.trans_le hK⟩

end WP.Probability
