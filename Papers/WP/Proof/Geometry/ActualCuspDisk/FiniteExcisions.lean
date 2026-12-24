import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact

/-! Finite first/last excursion replacement for Appendix N.2. Removed
time segments may cross other caps. The original cost is charged once. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace WP.V5.Spectral.CuspDisk

private theorem notMem_sInf_of_open {U : Set ℝ} (hU : IsOpen U) (hB : BddBelow U) :
    sInf U ∉ U := by
  intro h
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h)
  have hx : sInf U - ε / 2 ∈ U := hBall (by
    rw [mem_ball, Real.dist_eq]
    have he : sInf U - ε / 2 - sInf U = -(ε / 2) := by ring
    rw [he, abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  linarith [csInf_le hB hx]

private theorem notMem_sSup_of_open {U : Set ℝ} (hU : IsOpen U) (hB : BddAbove U) :
    sSup U ∉ U := by
  intro h
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h)
  have hx : sSup U + ε / 2 ∈ U := hBall (by
    rw [mem_ball, Real.dist_eq]
    have he : sSup U + ε / 2 - sSup U = ε / 2 := by ring
    rw [he, abs_of_pos (half_pos hε)]
    linarith)
  linarith [le_csSup hB hx]

private theorem measure_Ioc_add_of_le (μ : Measure ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    μ (Ioc a b) + μ (Ioc b c) = μ (Ioc a c) := by
  have hDis : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.mpr (fun _ h h' => (not_lt_of_ge h.2) h'.1)
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, measure_union hDis measurableSet_Ioc]

/-- If exterior segments and a cap's first-to-last span obey the same
length budget, the whole original segment does as well. Only finitely
many cap labels are needed, even if a path crosses their frontiers
infinitely often. -/
theorem edist_le_cost_of_finite_disjoint_open_excision
    {Y ι : Type*} [PseudoEMetricSpace Y] (f : ℝ → Y) (μ : Measure ℝ)
    (C₀ : ℝ≥0∞) (U : ι → Set ℝ) (hOpen : ∀ i, IsOpen (U i))
    (hDis : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))))
    (S : Finset ι) (a b : ℝ) (hab : a ≤ b)
    (hStart : ∀ i ∈ S, a ∉ U i) (hEnd : ∀ i ∈ S, b ∉ U i)
    (hExterior : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (∀ r ∈ Icc s t, ∀ i ∈ S, r ∉ U i) → edist (f s) (f t) ≤ C₀ * μ (Ioc s t))
    (hCap : ∀ i ∈ S, ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      s ∈ frontier (U i) → t ∈ frontier (U i) → edist (f s) (f t) ≤ C₀ * μ (Ioc s t)) :
    edist (f a) (f b) ≤ C₀ * μ (Ioc a b) := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
      exact hExterior a b le_rfl hab le_rfl (by simp)
  | @insert i S hi ih =>
      have hSide (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
          (hNoI : ∀ r ∈ Icc s t, r ∉ U i)
          (hS : ∀ j ∈ S, s ∉ U j) (hT : ∀ j ∈ S, t ∉ U j) :
          edist (f s) (f t) ≤ C₀ * μ (Ioc s t) := by
        apply ih s t hst hS hT
        · intro s' t' hs' hst' ht' hNo
          apply hExterior s' t' (hs.trans hs') hst' (ht'.trans ht)
          intro r hr j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hNoI r (Icc_subset_Icc hs' ht' hr)
          · exact hNo r hr j hj
        · intro j hj s' t' hs' hst' ht' hsFront htFront
          exact hCap j (Finset.mem_insert_of_mem hj) s' t' (hs.trans hs') hst'
            (ht'.trans ht) hsFront htFront
      let V := Icc a b ∩ U i
      have haVi : a ∉ U i := hStart i (Finset.mem_insert_self _ _)
      have hbVi : b ∉ U i := hEnd i (Finset.mem_insert_self _ _)
      have haS (j : ι) (hj : j ∈ S) : a ∉ U j := hStart j (Finset.mem_insert_of_mem hj)
      have hbS (j : ι) (hj : j ∈ S) : b ∉ U j := hEnd j (Finset.mem_insert_of_mem hj)
      by_cases hV : V.Nonempty
      · have hVDef : V = Ioo a b ∩ U i := by
          ext t
          constructor
          · rintro ⟨ht, hti⟩
            have hta : a < t := lt_of_le_of_ne ht.1 (fun e => haVi (e ▸ hti))
            have htb : t < b := lt_of_le_of_ne ht.2 (fun e => hbVi (e ▸ hti))
            exact ⟨⟨hta,htb⟩,hti⟩
          · rintro ⟨ht,hti⟩
            exact ⟨Ioo_subset_Icc_self ht,hti⟩
        have hVO : IsOpen V := by rw [hVDef]; exact isOpen_Ioo.inter (hOpen i)
        have hBelow : BddBelow V := ⟨a, fun _ ht => ht.1.1⟩
        have hAbove : BddAbove V := ⟨b, fun _ ht => ht.1.2⟩
        let s := sInf V
        let t := sSup V
        have hs : a ≤ s := le_csInf hV fun _ hr => hr.1.1
        have ht : t ≤ b := csSup_le hV fun _ hr => hr.1.2
        obtain ⟨r, hr⟩ := hV
        have hst : s ≤ t := (csInf_le hBelow hr).trans (le_csSup hAbove hr)
        have hsV : s ∉ V := notMem_sInf_of_open hVO hBelow
        have htV : t ∉ V := notMem_sSup_of_open hVO hAbove
        have hsI : s ∈ Icc a b := ⟨hs,hst.trans ht⟩
        have htI : t ∈ Icc a b := ⟨hs.trans hst,ht⟩
        have hsClosure : s ∈ closure (U i) :=
          closure_mono (show V ⊆ U i from inter_subset_right) (csInf_mem_closure ⟨r,hr⟩ hBelow)
        have htClosure : t ∈ closure (U i) :=
          closure_mono (show V ⊆ U i from inter_subset_right) (csSup_mem_closure ⟨r,hr⟩ hAbove)
        have hsUI : s ∉ U i := fun hm => hsV ⟨hsI,hm⟩
        have htUI : t ∉ U i := fun hm => htV ⟨htI,hm⟩
        have hsFront : s ∈ frontier (U i) := by
          simpa only [frontier, (hOpen i).interior_eq] using
            (show s ∈ closure (U i) \ U i from ⟨hsClosure,hsUI⟩)
        have htFront : t ∈ frontier (U i) := by
          simpa only [frontier, (hOpen i).interior_eq] using
            (show t ∈ closure (U i) \ U i from ⟨htClosure,htUI⟩)
        have hsCore (j : ι) (hj : j ∈ S) : s ∉ U j :=
          fun h => Set.disjoint_left.mp (hDis (ne_of_mem_of_not_mem hj hi).symm) hsClosure (subset_closure h)
        have htCore (j : ι) (hj : j ∈ S) : t ∉ U j :=
          fun h => Set.disjoint_left.mp (hDis (ne_of_mem_of_not_mem hj hi).symm) htClosure (subset_closure h)
        have hLeft : edist (f a) (f s) ≤ C₀ * μ (Ioc a s) := by
          apply hSide a s le_rfl hs (hst.trans ht) _ haS hsCore
          intro z hz hui
          have hzV : z ∈ V := ⟨Icc_subset_Icc le_rfl (hst.trans ht) hz,hui⟩
          have he : z = s := le_antisymm hz.2 (csInf_le hBelow hzV)
          exact hsV (he ▸ hzV)
        have hRight : edist (f t) (f b) ≤ C₀ * μ (Ioc t b) := by
          apply hSide t b (hs.trans hst) ht le_rfl _ htCore hbS
          intro z hz hui
          have hzV : z ∈ V := ⟨Icc_subset_Icc (hs.trans hst) le_rfl hz,hui⟩
          have he : z = t := le_antisymm (le_csSup hAbove hzV) hz.1
          exact htV (he ▸ hzV)
        have hMiddle := hCap i (Finset.mem_insert_self _ _) s t hs hst ht hsFront htFront
        calc
          _ ≤ edist (f a) (f s) + (edist (f s) (f t) + edist (f t) (f b)) :=
            (edist_triangle _ (f s) _).trans (add_le_add le_rfl (edist_triangle _ (f t) _))
          _ ≤ C₀ * μ (Ioc a s) + (C₀ * μ (Ioc s t) + C₀ * μ (Ioc t b)) :=
            add_le_add hLeft (add_le_add hMiddle hRight)
          _ = C₀ * μ (Ioc a b) := by
            rw [← mul_add, measure_Ioc_add_of_le μ hst ht, ← mul_add,
              measure_Ioc_add_of_le μ hs (hst.trans ht)]
      · apply hSide a b le_rfl hab le_rfl _ haS hbS
        intro z hz hui
        exact hV ⟨z,hz,hui⟩

end WP.V5.Spectral.CuspDisk
