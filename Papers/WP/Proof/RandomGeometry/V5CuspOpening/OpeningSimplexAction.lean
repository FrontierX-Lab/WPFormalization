import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveTreeMeasure
import Mathlib.MeasureTheory.Group.Prod

/-! The omitted boundary simplex coordinate can be exchanged with any
printed coordinate with its original Lebesgue normalization. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace WP.V5.CuspOpening

/-- Exchange a free coordinate with the omitted physical boundary amount. -/
def exchangeOpeningOmitted {k : ℕ} (L : ℝ) (i : Fin (k+1))
    (x : Fin (k+1) → ℝ) : Fin (k+1) → ℝ :=
  Function.update x i (openingLastCoordinate L x)

private theorem exchange_opening_omitted_sum {k : ℕ} (L : ℝ) (i : Fin (k+1))
    (x : Fin (k+1) → ℝ) :
    ∑ j, exchangeOpeningOmitted L i x j = L/2-x i := by
  rw [Fin.sum_univ_succAbove (exchangeOpeningOmitted L i x) i]
  simp only [exchangeOpeningOmitted,Function.update_self,
    Function.update_of_ne (Fin.succAbove_ne _ _),openingLastCoordinate]
  rw [Fin.sum_univ_succAbove x i]
  ring

theorem exchange_opening_omitted_last {k : ℕ} (L : ℝ) (i : Fin (k+1))
    (x : Fin (k+1) → ℝ) :
    openingLastCoordinate L (exchangeOpeningOmitted L i x) = x i := by
  rw [openingLastCoordinate,exchange_opening_omitted_sum]
  ring

private theorem exchange_opening_omitted_involutive {k : ℕ} (L : ℝ) (i : Fin (k+1)) :
    Function.Involutive (exchangeOpeningOmitted L i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    rw [show exchangeOpeningOmitted L i (exchangeOpeningOmitted L i x) i =
      openingLastCoordinate L (exchangeOpeningOmitted L i x) by simp [exchangeOpeningOmitted]]
    exact exchange_opening_omitted_last L i x
  · simp [exchangeOpeningOmitted,h]

private theorem exchange_opening_omitted_domain {k : ℕ} (L : ℝ) (i : Fin (k+1)) :
    (exchangeOpeningOmitted L i) ⁻¹' openingSimplexFree (k+1) L = openingSimplexFree (k+1) L := by
  have hForward {x : Fin (k+1) → ℝ} (hx : x ∈ openingSimplexFree (k+1) L) :
      exchangeOpeningOmitted L i x ∈ openingSimplexFree (k+1) L := by
    obtain ⟨hPos,hSum⟩ := hx
    constructor
    · intro j
      by_cases h : j = i
      · subst j
        simpa only [exchangeOpeningOmitted,Function.update_self,openingLastCoordinate] using
          sub_pos.mpr hSum
      · simpa only [exchangeOpeningOmitted,Function.update_of_ne h] using hPos j
    · rw [exchange_opening_omitted_sum]
      exact sub_lt_self _ (hPos i)
  ext x
  change exchangeOpeningOmitted L i x ∈ openingSimplexFree (k+1) L ↔ x ∈ openingSimplexFree (k+1) L
  exact ⟨fun h => exchange_opening_omitted_involutive L i x ▸ hForward h, hForward⟩

/-- The reanchoring preserves the original coordinate Lebesgue measure.
On the selected coordinate, with every other amount frozen, this is
literal reflection and translation on the real line. -/
theorem exchange_opening_omitted_volume {k : ℕ} (L : ℝ) (i : Fin (k+1)) :
    MeasurePreserving (exchangeOpeningOmitted L i)
      (volume : Measure (Fin (k+1) → ℝ)) volume := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i
  let Y := Fin k → ℝ
  let μ := (volume : Measure ℝ).prod (volume : Measure Y)
  let shift (y : Y) : ℝ := L/2-∑ j, y j
  let swap (p : ℝ × Y) : ℝ × Y := (shift p.2-p.1,p.2)
  have hSwap : Measurable swap := by
    dsimp only [swap,shift]
    exact ((measurable_const.sub (Finset.measurable_sum _ (fun j _ =>
      (measurable_pi_apply j).comp measurable_snd))).sub measurable_fst).prodMk measurable_snd
  have hμ : MeasurePreserving swap μ μ := by
    refine ⟨hSwap,?_⟩
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hSwap hA,Measure.prod_apply_symm (hSwap hA),Measure.prod_apply_symm hA]
    apply lintegral_congr
    intro y
    have hReflect := Measure.measurePreserving_sub_left (volume : Measure ℝ) (shift y)
    have hSec : MeasurableSet ((fun r : ℝ => (r,y)) ⁻¹' A) :=
      (measurable_id.prodMk measurable_const) hA
    have he : ((fun r : ℝ => (r,y)) ⁻¹' (swap ⁻¹' A)) =
        (fun r : ℝ => shift y-r) ⁻¹' ((fun r : ℝ => (r,y)) ⁻¹' A) := rfl
    rw [he,←Measure.map_apply hReflect.measurable hSec,hReflect.map_eq]
  have hE : MeasurePreserving E (volume : Measure (Fin (k+1) → ℝ)) μ :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i
  have hEq (x : Fin (k+1) → ℝ) : E (exchangeOpeningOmitted L i x) = swap (E x) := by
    apply Prod.ext
    · change exchangeOpeningOmitted L i x i = L/2-∑ j, x (i.succAbove j)-x i
      simp only [exchangeOpeningOmitted,Function.update_self,openingLastCoordinate]
      rw [Fin.sum_univ_succAbove x i]
      ring
    · change (fun j : Fin k => exchangeOpeningOmitted L i x (i.succAbove j)) =
        fun j => x (i.succAbove j)
      funext j
      simp [exchangeOpeningOmitted,Fin.succAbove_ne]
  convert (hE.symm.comp hμ).comp hE using 1
  funext x
  change exchangeOpeningOmitted L i x = E.symm (swap (E x))
  rw [←hEq,E.symm_apply_apply]

/-- The same actual restriction is invariant under moving the omitted
boundary coordinate at any positive waist. -/
theorem exchange_opening_omitted_simplex_measure {k : ℕ} (L : ℝ) (i : Fin (k+1)) :
    MeasurePreserving (exchangeOpeningOmitted L i)
      (openingSimplexMeasure (k+1) L) (openingSimplexMeasure (k+1) L) := by
  simp only [openingSimplexMeasure,Nat.succ_ne_zero,ite_false]
  have h := (exchange_opening_omitted_volume L i).restrict_preimage
    (opening_simplex_free_measurable (k+1) L)
  rwa [exchange_opening_omitted_domain] at h


/-- All actual boundary labels of the simplex, including the one
satisfying the fixed sum constraint. -/
def openingFullLabels {k : ℕ} (L : ℝ) (x : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.lastCases (openingLastCoordinate L x) x

/-- Reindex the actual full labels and then read the free ones again. -/
def reindexOpeningSimplex {k : ℕ} (L : ℝ) (σ : Equiv.Perm (Fin (k+1)))
    (x : Fin k → ℝ) (j : Fin k) : ℝ :=
  openingFullLabels L x (σ j.castSucc)

private theorem opening_full_labels_sum {k : ℕ} (L : ℝ) (x : Fin k → ℝ) :
    ∑ j, openingFullLabels L x j = L/2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [openingFullLabels,Fin.lastCases_castSucc,Fin.lastCases_last,openingLastCoordinate]
  ring

theorem reindex_opening_full_labels {k : ℕ} (L : ℝ) (σ : Equiv.Perm (Fin (k+1)))
    (x : Fin k → ℝ) (j : Fin (k+1)) :
    openingFullLabels L (reindexOpeningSimplex L σ x) j = openingFullLabels L x (σ j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hSum : (∑ i, openingFullLabels L x (σ i)) = L/2 :=
      (Equiv.sum_comp σ _).trans (opening_full_labels_sum L x)
    rw [Fin.sum_univ_castSucc] at hSum
    simp only [openingFullLabels,Fin.lastCases_last,openingLastCoordinate]
    change L/2-(∑ i : Fin k, openingFullLabels L x (σ i.castSucc)) =
      openingFullLabels L x (σ (Fin.last k))
    linarith
  · simp [openingFullLabels,reindexOpeningSimplex]

private theorem reindex_opening_simplex_domain {k : ℕ} (L : ℝ)
    (σ : Equiv.Perm (Fin (k+1))) :
    (reindexOpeningSimplex L σ) ⁻¹' openingSimplexFree k L = openingSimplexFree k L := by
  have hPos (y : Fin k → ℝ) :
      y ∈ openingSimplexFree k L ↔ ∀ j, 0 < openingFullLabels L y j := by
    constructor
    · intro hy j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [openingFullLabels,openingLastCoordinate] using sub_pos.mpr hy.2
      · simpa [openingFullLabels] using hy.1 i
    · intro h
      refine ⟨fun j => ?_,?_⟩
      · simpa [openingFullLabels] using h j.castSucc
      · have hLast := h (Fin.last k)
        exact sub_pos.mp (by simpa [openingFullLabels,openingLastCoordinate] using hLast)
  ext x
  change reindexOpeningSimplex L σ x ∈ openingSimplexFree k L ↔ x ∈ openingSimplexFree k L
  rw [hPos,hPos]
  simp_rw [reindex_opening_full_labels]
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact h i
  · intro h i
    exact h (σ i)

private theorem reindex_opening_simplex_swap_volume {k : ℕ} (L : ℝ) (a b : Fin (k+2)) :
    MeasurePreserving (reindexOpeningSimplex L (Equiv.swap a b))
      (volume : Measure (Fin (k+1) → ℝ)) volume := by
  have hExchange (i : Fin (k+1)) :
      MeasurePreserving (reindexOpeningSimplex L (Equiv.swap (Fin.last (k+1)) i.castSucc))
        (volume : Measure (Fin (k+1) → ℝ)) volume := by
    convert exchange_opening_omitted_volume L i using 1
    funext x j
    by_cases h : j = i
    · subst j
      simp [reindexOpeningSimplex,openingFullLabels,exchangeOpeningOmitted]
    · simp [reindexOpeningSimplex,openingFullLabels,exchangeOpeningOmitted,
        Equiv.swap_apply_def,Fin.castSucc_ne_last,h]
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun i => hExchange i) b
    convert MeasurePreserving.id (volume : Measure (Fin (k+1) → ℝ)) using 1
    funext x j
    simp [reindexOpeningSimplex,openingFullLabels]
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [Equiv.swap_comm _ (Fin.last (k+1))]
      exact hExchange i
    · have hPerm := volume_measurePreserving_piCongrLeft
        (fun _ : Fin (k+1) => ℝ) (Equiv.swap i j)
      convert hPerm using 1
      funext x l
      have hEval : (MeasurableEquiv.piCongrLeft (fun _ : Fin (k+1) => ℝ)
          (Equiv.swap i j)) x l = x (Equiv.swap i j l) := by
        have hh := MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap i j)
          (β := fun _ : Fin (k+1) => ℝ) x ((Equiv.swap i j).symm l)
        rw [(Equiv.swap i j).apply_symm_apply l] at hh
        simpa using hh
      rw [hEval]
      by_cases hi : l = i
      · subst l
        simp [reindexOpeningSimplex,openingFullLabels]
      · by_cases hj : l = j
        · subst l
          simp [reindexOpeningSimplex,openingFullLabels]
        · simp [reindexOpeningSimplex,openingFullLabels,Equiv.swap_apply_def,hi,hj]

/-- Every reanchoring of the positive boundary labels preserves the
physical simplex measure, including the actual omitted coordinate. -/
theorem reindex_opening_simplex_measure {k : ℕ} (L : ℝ) (σ : Equiv.Perm (Fin (k+2))) :
    MeasurePreserving (reindexOpeningSimplex L σ) (openingSimplexMeasure (k+1) L)
      (openingSimplexMeasure (k+1) L) := by
  have hVolume (ρ : Equiv.Perm (Fin (k+2))) :
      MeasurePreserving (reindexOpeningSimplex L ρ) (volume : Measure (Fin (k+1) → ℝ)) volume := by
    induction ρ using Equiv.Perm.swap_induction_on with
    | one =>
      convert MeasurePreserving.id (volume : Measure (Fin (k+1) → ℝ)) using 1
      funext x j
      simp [reindexOpeningSimplex,openingFullLabels]
    | swap_mul ρ a b hab ih =>
      convert ih.comp (reindex_opening_simplex_swap_volume L a b) using 1
      funext x j
      change reindexOpeningSimplex L (Equiv.swap a b * ρ) x j =
        openingFullLabels L (reindexOpeningSimplex L (Equiv.swap a b) x) (ρ j.castSucc)
      rw [reindex_opening_full_labels]
      rfl
  simp only [openingSimplexMeasure,Nat.succ_ne_zero,ite_false]
  have h := (hVolume σ).restrict_preimage (opening_simplex_free_measurable (k+1) L)
  rwa [reindex_opening_simplex_domain] at h

/-- In the higher-degree BMZ branch, both independent boundary amount
lists move together under the same cyclic reanchoring. -/
theorem reindex_opening_simplex_pair_measure {k : ℕ} (L : ℝ)
    (σ : Equiv.Perm (Fin (k+2))) :
    let ν := (openingSimplexMeasure (k+1) L).prod (openingSimplexMeasure (k+1) L)
    MeasurePreserving
      (fun p => (reindexOpeningSimplex L σ p.1,reindexOpeningSimplex L σ p.2)) ν ν := by
  let _ : SigmaFinite (openingSimplexMeasure (k+1) L) := by
    simp only [openingSimplexMeasure,Nat.succ_ne_zero,ite_false]
    infer_instance
  exact (reindex_opening_simplex_measure L σ).prod (reindex_opening_simplex_measure L σ)

end WP.V5.CuspOpening
