import Papers.WP.Proof.RandomGeometry.V5CuspOpening.TotalOpeningTrial
import Vendor.Luzin.AnalyticNullMeasurable

/-! Borel majorants of the original cutoff failure on finite WP laws. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Topology Function
open scoped UpperHalfPlane ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.ActualCutFibres WP.V5.Local.WeilPetersson.Classical
open WP.V5.DenseCapCount

attribute [local instance] totalRepresentationMeasurable totalRepresentationBorel

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (Z : Set (Fin n))

private def actualFiniteOpeningTrials (o : ℍ) (a E : ℝ≥0∞) :
    Set (TotalRepresentation P Z × C(ℍ,ℝ)) :=
  (fun p => (openingRepresentationOfTotal p.1,p.2)) ⁻¹' openingCutoffTrials o a E

private theorem measurableSet_finite_opening_trials (o : ℍ) (a E : ℝ≥0∞) :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    MeasurableSet (actualFiniteOpeningTrials P Z o a E) :=
  (measurableSet_opening_cutoff_trials o a E).preimage
    ((continuous_opening_representation_of_total.measurable.comp measurable_fst).prodMk
      measurable_snd)

private theorem finite_opening_trial_exists_iff (ρ : TotalRepresentation P Z)
    (o : ℍ) (a E : ℝ≥0∞) :
    (∃ f : C(ℍ,ℝ), (ρ,f) ∈ actualFiniteOpeningTrials P Z o a E) ↔
      totalModuliHasOpeningCutoff P Z a E (totalQuotientProjection P Z ρ) := by
  let σ : MarkedRepresentation P ρ.val.1.val := ⟨ρ.val.2,ρ.property⟩
  exact (has_actual_core_opening_cutoff_iff_marked_trial_exists σ o a E).symm

set_option maxHeartbeats 1400000 in
-- The trial relation is projected from the raw Polish space to a countable real coding.
/-- The actual joint failure event under any finite WP law has a Borel
majorant of exactly the same measure. -/
theorem total_opening_cutoff_borel_rejection_finite (o : ℍ) (a E : ℝ≥0∞)
    (μ : Measure (TotalModuli P Z)) [IsFiniteMeasure μ] :
    let bad := {x | ¬totalModuliHasOpeningCutoff P Z a E x}
    ∃ B : Set (TotalModuli P Z), MeasurableSet B ∧ bad ⊆ B ∧ B =ᵐ[μ] bad ∧ μ B = μ bad := by
  classical
  intro bad
  let Y := TotalModuli P Z
  let X := TotalRepresentation P Z
  let M := totalQuotientProjection P Z
  let : MeasurableSpace.CountablySeparated Y := unmarked_fricke_countably_separated P Z
  obtain ⟨S,hS,hSM,hSep⟩ := exists_countable_separating Y MeasurableSet (univ : Set Y)
  let : Countable S := hS.to_subtype
  let V := S → ℝ
  let code (x : Y) (i : S) : ℝ := if x ∈ i.val then 1 else 0
  have hCode : Measurable code := Measurable.of_eval fun i =>
    Measurable.ite (hSM i.val i.property) measurable_const measurable_const
  have hInj : Injective code := by
    intro x y hxy
    apply hSep x (mem_univ _) y (mem_univ _)
    intro A hA
    have h := congrFun hxy ⟨A,hA⟩
    change (if x ∈ A then (1:ℝ) else 0) = (if y ∈ A then 1 else 0) at h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx,hy] at h ⊢
  let success : Set Y := {y | totalModuliHasOpeningCutoff P Z a E y}
  have hAna : AnalyticSet (code '' success) := by
    have hM : Measurable M := measurable_totalQuotientProjection P Z
    have hSurj : Surjective M := surjective_totalQuotientProjection P Z
    let : MeasurableSpace C(ℍ,ℝ) := borel _
    let : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
    have hT : MeasurableSet (actualFiniteOpeningTrials P Z o a E) :=
      measurableSet_finite_opening_trials P Z o a E
    let T : Set ((X × C(ℍ,ℝ)) × V) := {p |
      p.1 ∈ actualFiniteOpeningTrials P Z o a E ∧ code (M p.1.1) = p.2}
    have hTB : MeasurableSet T := (hT.preimage measurable_fst).inter (measurableSet_eq_fun
      ((hCode.comp hM).comp (measurable_fst.comp measurable_fst)) measurable_snd)
    have hIm : Prod.snd '' T = code '' success := by
      ext v
      constructor
      · rintro ⟨⟨⟨ρ,f⟩,w⟩,⟨hf,he⟩,rfl⟩
        exact ⟨M ρ,(finite_opening_trial_exists_iff P Z ρ o a E).mp ⟨f,hf⟩,he⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨ρ,rfl⟩ := hSurj x
        obtain ⟨f,hf⟩ := (finite_opening_trial_exists_iff P Z ρ o a E).mpr hx
        exact ⟨((ρ,f),code (M ρ)),⟨hf,rfl⟩,rfl⟩
    obtain ⟨t,hB,hPolish⟩ := (raw_fricke_standard_borel P Z).polish
    let : TopologicalSpace X := t
    let : BorelSpace X := hB
    let : PolishSpace X := hPolish
    rw [←hIm]
    exact hTB.analyticSet.image_of_continuousOn continuous_snd.continuousOn
  have hPres : MeasurePreserving code μ (μ.map code) := ⟨hCode,rfl⟩
  have hGood := (MeasureTheory.AnalyticSet.nullMeasurableSet hAna
    (μ.map code)).preimage hPres.quasiMeasurePreserving
  have hPre : code ⁻¹' (code '' success) = success := Set.preimage_image_eq _ hInj
  rw [hPre] at hGood
  have hBad : NullMeasurableSet bad μ := hGood.compl
  exact ⟨toMeasurable μ bad,measurableSet_toMeasurable _ _,subset_toMeasurable _ _,
    hBad.toMeasurable_ae_eq,measure_toMeasurable _⟩

end WP.V5.CuspOpening
