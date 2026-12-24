import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.PrefixRN

/-! Exact zero-boundary proof for the canonical weak BC cells. No source
admission or change of the incoming root/leaf convention is used. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

/-- Each stored child type is nonzero outside ordinary Lebesgue hyperplanes. -/
theorem angleVolume_ae_nonzero (s : Shape) :
    ∀ᵐ x ∂angleVolume s, ∀ i, (x i).1 ≠ 0 ∧ (x i).2 ≠ 0 := by
  have hfst : (volume : Measure (ℝ × ℝ)) {p | p.1 = 0} = 0 := by
    rw [Measure.volume_eq_prod]
    have heq : {p : ℝ × ℝ | p.1 = 0} = {(0 : ℝ)} ×ˢ (univ : Set ℝ) := by
      ext p
      simp
    rw [heq, Measure.prod_prod]
    simp
  have hsnd : (volume : Measure (ℝ × ℝ)) {p | p.2 = 0} = 0 := by
    rw [Measure.volume_eq_prod]
    have heq : {p : ℝ × ℝ | p.2 = 0} = (univ : Set ℝ) ×ˢ {(0 : ℝ)} := by
      ext p
      simp
    rw [heq, Measure.prod_prod]
    simp
  have hp : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by simpa [ae_iff] using hfst
    have h2 : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by simpa [ae_iff] using hsnd
    exact h1.and h2
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin s.numNodes =>
    (volume : Measure (ℝ × ℝ))) i).ae hp

/-- Strengthening weak internal inequalities uses only nonzero coordinates.
The incoming root is deliberately not strengthened to θ>0. -/
theorem admissible_strict_of_nonzero (s : Shape) :
    ∀ θ x, Admissible θ s x → (∀ i, (x i).1 ≠ 0 ∧ (x i).2 ≠ 0) →
      StrictAdmissible θ s x := by
  induction s with
  | nil => intro θ x h _; exact h
  | node u l r hl hr =>
    cases u
    intro θ x h hn
    obtain ⟨hθ0, hθπ, hsum0, hsumπ, hleft, hright⟩ := h
    have hchildL : 0 ≤ (firstAngles l r x).1 := by
      have ht := (WP.V5.BC.admissible_type_bounds _ _ _
        ((legacy_admissible _ _ _).mpr hleft)).1
      exact ht
    have hchildR : 0 ≤ (firstAngles l r x).2 := by
      have ht := (WP.V5.BC.admissible_type_bounds _ _ _
        ((legacy_admissible _ _ _).mpr hright)).1
      exact ht
    have hroot := hn ⟨0, by simp only [BinaryTree.numNodes]; omega⟩
    have hnL : ∀ i, (leftCoordinates l r x i).1 ≠ 0 ∧
        (leftCoordinates l r x i).2 ≠ 0 := by
      intro i
      exact hn ⟨i.val + 1, by
        have := i.isLt
        simp only [BinaryTree.numNodes]
        omega⟩
    have hnR : ∀ i, (rightCoordinates l r x i).1 ≠ 0 ∧
        (rightCoordinates l r x i).2 ≠ 0 := by
      intro i
      exact hn ⟨l.numNodes + i.val + 1, by
        have := i.isLt
        simp only [BinaryTree.numNodes]
        omega⟩
    exact ⟨hθ0, hθπ, lt_of_le_of_ne hchildL (by
      simpa only [firstAngles] using hroot.1.symm), lt_of_le_of_ne hchildR (by
      simpa only [firstAngles] using hroot.2.symm), hsum0, hsumπ,
      hl _ _ hleft hnL, hr _ _ hright hnR⟩

/-- Both cells are the SAME measure, including θ=0 and a zero-dimensional leaf. -/
theorem cellMeasure_eq_strict (θ : ℝ) (s : Shape) :
    cellMeasure θ s = (angleVolume s).restrict {x | StrictAdmissible θ s x} := by
  unfold cellMeasure
  apply Measure.restrict_congr_set
  filter_upwards [angleVolume_ae_nonzero s] with x hx
  exact propext ⟨fun h => admissible_strict_of_nonzero s θ x h hx,
    fun h => strictAdmissible_admissible s θ x h⟩

end WP.V5.Brownian.BC.Common.Followup
