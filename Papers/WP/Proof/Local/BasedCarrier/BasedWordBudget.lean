import Papers.WP.Proof.Local.BasedCarrier.ClosedWordCatalog
import Papers.WP.Proof.Local.TupleAnnular.ActualTupleBounds

/-! The actual finite primitive catalog of B union B^2 obeys Lambda_0.
This is the SAME original source catalog and physical word traces; no common
carrier coset or component classification is inferred from individual classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical Pointwise
namespace WP.V5.Local.BasedCarrier
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking

theorem shortBasedWords_mem_group {j : ℕ} (a : Fin j → PSL2) (Gamma : Subgroup PSL2)
    (ha : ∀ i, a i ∈ Gamma) (w : PSL2) (hw : w ∈ shortBasedWords a) : w ∈ Gamma := by
  have hB : ∀ b ∈ basedLetters a, b ∈ Gamma := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact ha i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact Gamma.inv_mem (ha i)
  rcases Finset.mem_union.mp hw with hw | hw
  · exact hB w hw
  · obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.mp hw
    exact Gamma.mul_mem (hB b hb) (hB c hc)

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (h : DeckRegularity S)
  (C : PrimitiveGeometry.{u,v} S)

theorem closedBasedWordCatalog_length_le {j : ℕ} (a : Fin j → PSL2)
    (D : WordRootFamily (sourceGroup S h) (shortBasedWords a))
    (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i, displacement (a i) ≤ R) :
    (∑ c ∈ closedWordCatalog S hc h C (shortBasedWords a) D, C.length c) ≤
      2 * R * (2 * (j : ℝ) + (2 * (j : ℝ)) ^ 2) := by
  exact (closedWordCatalog_total_length_le S hc h C _ D UpperHalfPlane.I).trans
    (shortBasedWords_total_displacement_le a R hR ha)

include hc in
/-- A genuine same-source finite catalog exists, with EXACT physical trace
union and the proved Lambda_0 sum-of-lengths budget. Its ordinary primitive
root existence is the only inherited external theorem used in this producer. -/
theorem exists_closedBasedWordCatalog {j : ℕ} (a : Fin j → PSL2)
    (haGamma : ∀ i, a i ∈ (sourceGroup S h).val.group)
    (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i, displacement (a i) ≤ R) :
    ∃ catalog : Finset C.Primitive,
      (⋃ c ∈ catalog, C.trace c) =
        (⋃ w : axialWords (shortBasedWords a), closedWordTrace S w.val) ∧
      (∑ c ∈ catalog, C.length c) ≤ 2 * R * (2 * (j : ℝ) + (2 * (j : ℝ)) ^ 2) := by
  obtain ⟨D⟩ := exists_wordRootFamily (sourceGroup S h) (shortBasedWords a)
    (shortBasedWords_mem_group a _ haGamma)
  exact ⟨closedWordCatalog S hc h C _ D, closedWordCatalog_trace S hc h C _ D,
    closedBasedWordCatalog_length_le S hc h C a D R hR ha⟩

end WP.V5.Local.BasedCarrier
