import Papers.WP.Proof.Critical.ShortConfigurationDartCounts

/-! A literal subdivision of a periodic curve at its finite actual
self-crossing parameters. The generic hypotheses will be proved for the
original primitive axis, rather than supplied as a desired network field. -/
noncomputable section
universe u
namespace WP.V5.Stage1.PrimitiveNetwork
open Set Finset WP.Critical.ShortConfiguration
open scoped Classical

variable {X : Type u}

def badParameters (f : ℝ → X) (ell : ℝ) : Set ℝ :=
  {s | s ∈ Ico 0 ell ∧ ∃ t ∈ Ico 0 ell, s ≠ t ∧ f s = f t}

def periodicBreaks (f : ℝ → X) (ell : ℝ) (hf : (badParameters f ell).Finite) : Finset ℝ :=
  insert 0 hf.toFinset

variable (f : ℝ → X) (ell : ℝ) (hell : 0 < ell) (hf : (badParameters f ell).Finite)

lemma zero_mem_periodicBreaks : 0 ∈ periodicBreaks f ell hf := mem_insert_self _ _

lemma bad_mem_periodicBreaks {s : ℝ} (hs : s ∈ badParameters f ell) :
    s ∈ periodicBreaks f ell hf := mem_insert_of_mem (hf.mem_toFinset.mpr hs)

include hell

lemma periodicBreaks_mem_period {s : ℝ} (hs : s ∈ periodicBreaks f ell hf) : s ∈ Ico 0 ell := by
  rcases mem_insert.mp hs with hs | hs
  · subst s
    exact ⟨le_rfl, hell⟩
  · exact (hf.mem_toFinset.mp hs).1

lemma periodic_start_nonneg (j : Fin (periodicBreaks f ell hf).card) :
    0 ≤ subdivisionStart (periodicBreaks f ell hf) j :=
  (periodicBreaks_mem_period f ell hell hf (subdivision_start_mem _ j)).1

lemma periodic_start_lt_end (j : Fin (periodicBreaks f ell hf).card) :
    subdivisionStart (periodicBreaks f ell hf) j < subdivisionEnd ell (periodicBreaks f ell hf) j :=
  subdivision_start_lt_end ell _ (fun _ hs => (periodicBreaks_mem_period f ell hell hf hs).2) j

lemma periodic_end_le_period (j : Fin (periodicBreaks f ell hf).card) :
    subdivisionEnd ell (periodicBreaks f ell hf) j ≤ ell := by
  unfold subdivisionEnd
  split_ifs with hnext
  · exact (periodicBreaks_mem_period f ell hell hf
      ((periodicBreaks f ell hf).orderEmbOfFin_mem rfl _)).2.le
  · exact le_rfl

lemma periodic_interval_subset (j : Fin (periodicBreaks f ell hf).card) :
    Ico (subdivisionStart (periodicBreaks f ell hf) j)
      (subdivisionEnd ell (periodicBreaks f ell hf) j) ⊆ Ico 0 ell := by
  intro t ht
  exact ⟨(periodic_start_nonneg f ell hell hf j).trans ht.1,
    ht.2.trans_le (periodic_end_le_period f ell hell hf j)⟩

lemma periodic_interval_injective (j : Fin (periodicBreaks f ell hf).card) :
    InjOn f (Ico (subdivisionStart (periodicBreaks f ell hf) j)
      (subdivisionEnd ell (periodicBreaks f ell hf) j)) := by
  intro s hs t ht he
  by_contra hne
  have hsP := periodic_interval_subset f ell hell hf j hs
  have htP := periodic_interval_subset f ell hell hf j ht
  have hsb := bad_mem_periodicBreaks f ell hf (show s ∈ badParameters f ell from
    ⟨hsP, t, htP, hne, he⟩)
  have htb := bad_mem_periodicBreaks f ell hf (show t ∈ badParameters f ell from
    ⟨htP, s, hsP, (fun h => hne h.symm), he.symm⟩)
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact subdivision_no_breakpoint_inside ell _ j htb ⟨hs.1.trans_lt hst, ht.2⟩
  · exact subdivision_no_breakpoint_inside ell _ j hsb ⟨ht.1.trans_lt hts, hs.2⟩

lemma periodic_interior_avoids_vertices (j : Fin (periodicBreaks f ell hf).card) :
    Disjoint (f '' Ioo (subdivisionStart (periodicBreaks f ell hf) j)
      (subdivisionEnd ell (periodicBreaks f ell hf) j))
      ((periodicBreaks f ell hf).image f : Set X) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨s, hs, rfl⟩ ht
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp ht
  by_cases hst : s = t
  · exact subdivision_no_breakpoint_inside ell _ j (hst ▸ ht) hs
  · have hsP := periodic_interval_subset f ell hell hf j ⟨hs.1.le, hs.2⟩
    have htP := periodicBreaks_mem_period f ell hell hf ht
    exact subdivision_no_breakpoint_inside ell _ j
      (bad_mem_periodicBreaks f ell hf ⟨hsP, t, htP, hst, he.symm⟩) hs

lemma periodic_interiors_disjoint {j k : Fin (periodicBreaks f ell hf).card} (hjk : j ≠ k) :
    Disjoint (f '' Ioo (subdivisionStart (periodicBreaks f ell hf) j)
      (subdivisionEnd ell (periodicBreaks f ell hf) j))
      (f '' Ioo (subdivisionStart (periodicBreaks f ell hf) k)
        (subdivisionEnd ell (periodicBreaks f ell hf) k)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨s, hs, he⟩ ⟨t, ht, hte⟩
  have hst : s = t := by
    by_contra hne
    have hsP := periodic_interval_subset f ell hell hf j ⟨hs.1.le, hs.2⟩
    have htP := periodic_interval_subset f ell hell hf k ⟨ht.1.le, ht.2⟩
    exact subdivision_no_breakpoint_inside ell _ j
      (bad_mem_periodicBreaks f ell hf ⟨hsP, t, htP, hne, he.trans hte.symm⟩) hs
  subst t
  exact hjk (subdivision_interval_unique ell _ ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩)

end WP.V5.Stage1.PrimitiveNetwork
