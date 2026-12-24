import Papers.WP.Proof.Local.SamplingCounting.Primitive
import Mathlib.Probability.Kernel.MeasurableLIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace WP.V5.Local.DeckPathBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting

/-- Actual counting of the Borel section in the SAME group, with no chosen
enumeration. It is used only to test whether a section is empty. -/
def deckSectionCount {S : Type*} (Gamma : S → SurfaceGroup) (A : Set (S × PSL2))
    (s : S) : ℝ≥0∞ := subgroupCounting (Gamma s).val {g | (s,g) ∈ A}

theorem measurable_deckSectionCount {S : Type*} [MeasurableSpace S]
    (Gamma : S → SurfaceGroup) (hGamma : Measurable Gamma)
    (A : Set (S × PSL2)) (hA : MeasurableSet A) : Measurable (deckSectionCount Gamma A) :=
  Kernel.measurable_kernel_prodMk_left (κ := subgroupCountingKernel.comap Gamma hGamma) hA

theorem deckSectionCount_zero_iff {S : Type*} [MeasurableSpace S]
    (Gamma : S → SurfaceGroup) (A : Set (S × PSL2)) (hA : MeasurableSet A) (s : S) :
    deckSectionCount Gamma A s=0 ↔ ¬∃ g : PSL2, g ∈ (Gamma s).val.group ∧ (s,g) ∈ A := by
  have hs : MeasurableSet {g : PSL2 | (s,g) ∈ A} := hA.preimage measurable_prodMk_left
  rw [deckSectionCount,subgroupCounting,Measure.restrict_apply hs,Measure.count_eq_zero_iff]
  constructor
  · intro he ⟨g,hg,hgA⟩
    have hn : g ∈ ({g | (s,g) ∈ A} ∩ ((Gamma s).val.group : Set PSL2)) := ⟨hgA,hg⟩
    rw [he] at hn
    exact hn
  · intro he
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro g ⟨hgA,hg⟩
    exact he ⟨g,hg,hgA⟩

/-- Existential quantification over the actual varying discrete subgroup
preserves Borel section relations. The count is the literal already proved
Chabauty counting kernel, not an arbitrary measure or selector premise. -/
theorem measurableSet_exists_deck {S : Type*} [MeasurableSpace S]
    (Gamma : S → SurfaceGroup) (hGamma : Measurable Gamma)
    (A : Set (S × PSL2)) (hA : MeasurableSet A) :
    MeasurableSet {s | ∃ g : PSL2, g ∈ (Gamma s).val.group ∧ (s,g) ∈ A} := by
  have h := ((measurableSet_singleton 0).preimage
    (measurable_deckSectionCount Gamma hGamma A hA)).compl
  convert h using 1
  ext s
  simp only [mem_ofPred_eq,mem_compl_iff,mem_preimage,mem_singleton_iff,
    deckSectionCount_zero_iff Gamma A hA,not_not]

theorem measurableSet_deckMembership :
    MeasurableSet {p : SurfaceGroup × PSL2 | p.2 ∈ p.1.val.group} := by
  have h := ((measurableSet_singleton 0).preimage (measurable_rootCount 1)).compl
  convert h using 1
  ext p
  simp only [mem_ofPred_eq,mem_compl_iff,mem_preimage,mem_singleton_iff,
    rootCount_one_zero_iff,not_not]

end WP.V5.Local.DeckPathBorel
