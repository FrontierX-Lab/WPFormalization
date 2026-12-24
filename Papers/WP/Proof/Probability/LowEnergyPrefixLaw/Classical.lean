import Papers.WP.Proof.Probability.LowEnergyPrefixLaw.Definitions
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Dense continuity endpoints give the original half-open interval basis on
`[0, 1/4)`. The left sentinel is outside the space and retains the atom at zero. -/
noncomputable section
set_option autoImplicit false
namespace WP.Probability.LowEnergyPrefixLaw
universe u
open Set Filter MeasureTheory TopologicalSpace
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ModelGap
open WP.V5.Stage1.CriticalActualGap
open scoped ENNReal _root_.Topology

local notation "E" => ActualOperator.LowEnergy

local instance : LocallyCompactSpace E := isLocallyClosed_Ico.locallyCompactSpace

private theorem exists_dense_continuity_endpoints (Q : ProbabilityMeasure (PointMeasure E)) :
    ∃ D : Set ℝ, D.Countable ∧ Dense D ∧
      ∀ (x : E), x.val ∈ D → ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ.toMeasure {x} = 0 := by
  obtain ⟨ν,hfinite,_,hnull⟩ := exists_finitePointMeasureControl Q
  let : IsFiniteMeasure ν := hfinite
  let S := {x : E | 0 < ν {x}}
  have hS : S.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν)
      (fun x : E => measurableSet_singleton x)
      (fun _ _ hne => disjoint_singleton.mpr hne)
  let B := Subtype.val '' S
  have hB : B.Countable := hS.image Subtype.val
  obtain ⟨D,hD,hDc,hDense⟩ := (hB.dense_compl ℝ).exists_countable_dense_subset
  refine ⟨D,hDc,hDense,?_⟩
  intro x hx
  apply (hnull {x} (measurableSet_singleton x)).mp
  by_contra h
  exact hD hx ⟨x,pos_iff_ne_zero.mpr h,rfl⟩

private def availableEndpoints (D : Set ℝ) : Set ℝ := {-1} ∪ (D ∩ Ioo 0 (1/4))

private theorem endpoint_lt (D : Set ℝ) (a : availableEndpoints D) : a.val < 1/4 := by
  rcases a.property with h|h
  · rw [mem_singleton_iff.mp h]; norm_num
  · exact h.2.2

private def lowHalfOpenWindow (D : Set ℝ) (a b : availableEndpoints D) : RelCompactBorelWindow E where
  carrier := {x | a.val < x.val ∧ x.val ≤ b.val}
  measurableSet := (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)
  compactClosure := by
    apply ((lowPrefixWindow b.val (endpoint_lt D b)).compactClosure).of_isClosed_subset
      isClosed_closure
    exact closure_mono fun _ h => h.2

private def lowWindowFamily (D : Set ℝ) : Set (RelCompactBorelWindow E) :=
  range (fun p : availableEndpoints D × availableEndpoints D => lowHalfOpenWindow D p.1 p.2)

private theorem exists_low_window_local (D : Set ℝ) (hD : Dense D)
    {U : Set E} (hU : IsOpen U) (x : E) (hx : x ∈ U) :
    ∃ B ∈ lowWindowFamily D, x ∈ interior B.carrier ∧ B.carrier ⊆ U := by
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hU x hx
  have hTop : x.val < min (x.val+ε) (1/4) :=
    lt_min (lt_add_of_pos_right _ hε) x.property.2
  obtain ⟨b,hb,hbD⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hTop)
  let v : availableEndpoints D := ⟨b,Or.inr ⟨hbD,x.property.1.trans_lt hb.1,hb.2.trans_le (min_le_right _ _)⟩⟩
  by_cases h0 : x.val = 0
  · let a : availableEndpoints D := ⟨-1,Or.inl rfl⟩
    refine ⟨lowHalfOpenWindow D a v,⟨(a,v),rfl⟩,?_,?_⟩
    · have hOpen : IsOpen {y : E | y.val < b} := isOpen_lt continuous_subtype_val continuous_const
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset (hOpen.mem_nhds hb.1) ?_
      intro y hy
      change (-1:ℝ) < y.val ∧ y.val ≤ b
      exact ⟨by linarith [y.property.1],hy.le⟩
    · intro y hy
      apply hBall
      rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,h0]
      have hby : y.val ≤ b := hy.2
      rw [sub_zero,abs_of_nonneg y.property.1]
      have hbe := hb.2.trans_le (min_le_left _ _)
      linarith
  · have hpos : 0 < x.val := lt_of_le_of_ne x.property.1 (Ne.symm h0)
    have hBot : max 0 (x.val-ε) < x.val := max_lt hpos (sub_lt_self _ hε)
    obtain ⟨a,ha,haD⟩ := hD.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hBot)
    let u : availableEndpoints D := ⟨a,Or.inr
      ⟨haD,(le_max_left _ _).trans_lt ha.1,ha.2.trans x.property.2⟩⟩
    refine ⟨lowHalfOpenWindow D u v,⟨(u,v),rfl⟩,?_,?_⟩
    · have hOpen : IsOpen {y : E | a < y.val ∧ y.val < b} :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
      apply mem_interior_iff_mem_nhds.mpr
      exact mem_of_superset (hOpen.mem_nhds ⟨ha.2,hb.1⟩) (fun _ h => ⟨h.1,h.2.le⟩)
    · intro y hy
      apply hBall
      rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
      have hay : a < y.val := hy.1
      have hby : y.val ≤ b := hy.2
      have hla := (le_max_right 0 (x.val-ε)).trans_lt ha.1
      have hub := hb.2.trans_le (min_le_left _ _)
      exact ⟨by linarith,by linarith⟩

private theorem lowWindowFamily_is_basis (D : Set ℝ) (hDc : D.Countable) (hD : Dense D) :
    ContinuityWindowBasis E 0 (lowWindowFamily D) := by
  classical
  let J := availableEndpoints D
  let : Countable J := ((countable_singleton (-1 : ℝ)).union (hDc.mono inter_subset_left)).to_subtype
  let W := lowHalfOpenWindow D
  let lo : J := ⟨-1,Or.inl rfl⟩
  have hmem (a b : J) : W a b ∈ lowWindowFamily D := ⟨(a,b),rfl⟩
  refine ⟨countable_range _,⟨W lo lo,hmem _ _,?_⟩,?_,?_,?_,?_⟩
  · ext x
    exact ⟨fun h => (not_lt_of_ge h.2 h.1).elim,False.elim⟩
  · rintro _ ⟨⟨a,b⟩,rfl⟩ _ ⟨⟨c,d⟩,rfl⟩
    let l : J := if a.val ≤ c.val then c else a
    let r : J := if b.val ≤ d.val then b else d
    refine ⟨W l r,hmem _ _,?_⟩
    ext x
    change (l.val < x.val ∧ x.val ≤ r.val) ↔
      (a.val < x.val ∧ x.val ≤ b.val) ∧ (c.val < x.val ∧ x.val ≤ d.val)
    by_cases h₁ : a.val ≤ c.val <;> by_cases h₂ : b.val ≤ d.val <;>
      simp only [l,r,h₁,h₂,ite_true,ite_false] <;> constructor
    all_goals
      first
      | rintro ⟨ha,hb⟩
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
      | rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
        exact ⟨by linarith,by linarith⟩
  · rintro _ ⟨⟨a,b⟩,rfl⟩ _ ⟨⟨c,d⟩,rfl⟩
    by_cases hcd : c.val ≤ d.val
    · let l : J := if b.val ≤ c.val then b else c
      let r : J := if a.val ≤ d.val then d else a
      let P := W a l
      let Q := W r b
      have hl₁ : l.val ≤ b.val := by dsimp only [l]; split_ifs <;> linarith
      have hl₂ : l.val ≤ c.val := by dsimp only [l]; split_ifs <;> linarith
      have hr₁ : a.val ≤ r.val := by dsimp only [r]; split_ifs <;> linarith
      have hr₂ : d.val ≤ r.val := by dsimp only [r]; split_ifs <;> linarith
      have hPL (x : E) (h₁ : x.val ≤ b.val) (h₂ : x.val ≤ c.val) :
          x.val ≤ l.val := by dsimp only [l]; split_ifs <;> assumption
      have hQR (x : E) (h₁ : a.val < x.val) (h₂ : d.val < x.val) :
          r.val < x.val := by dsimp only [r]; split_ifs <;> assumption
      have hdis : Disjoint P.carrier Q.carrier := by
        apply disjoint_left.mpr
        intro x hp hq
        exact (not_lt_of_ge (hp.2.trans (hl₂.trans (hcd.trans hr₂)))) hq.1
      refine ⟨{P,Q},?_,?_,?_⟩
      · intro B hB
        rcases Finset.mem_insert.mp hB with h|h
        · exact h ▸ hmem _ _
        · exact (Finset.mem_singleton.mp h) ▸ hmem _ _
      · intro B hB C hC hne
        simp only [Finset.mem_insert,Finset.mem_singleton] at hB hC
        rcases hB with rfl|rfl <;> rcases hC with rfl|rfl
        · exact (hne rfl).elim
        · exact hdis
        · exact hdis.symm
        · exact (hne rfl).elim
      · ext x
        have hU : (x ∈ ⋃ B ∈ ({P,Q} : Finset _), B.carrier) ↔
            x ∈ P.carrier ∨ x ∈ Q.carrier := by
          constructor
          · intro h
            obtain ⟨B,hB,hx⟩ := mem_iUnion₂.mp h
            rcases Finset.mem_insert.mp hB with rfl|hB
            · exact Or.inl hx
            · rw [Finset.mem_singleton.mp hB] at hx
              exact Or.inr hx
          · rintro (h|h)
            · exact mem_iUnion₂.mpr ⟨P,Finset.mem_insert_self _ _,h⟩
            · exact mem_iUnion₂.mpr ⟨Q,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h⟩
        rw [hU]
        change ((a.val < x.val ∧ x.val ≤ l.val) ∨
          (r.val < x.val ∧ x.val ≤ b.val)) ↔
          (a.val < x.val ∧ x.val ≤ b.val) ∧ ¬ (c.val < x.val ∧ x.val ≤ d.val)
        constructor
        · rintro (⟨ha,hx⟩ | ⟨hx,hb⟩)
          · exact ⟨⟨ha,hx.trans hl₁⟩,fun h => (not_lt_of_ge (hx.trans hl₂)) h.1⟩
          · exact ⟨⟨hr₁.trans_lt hx,hb⟩,fun h => (not_lt_of_ge (h.2.trans hr₂)) hx⟩
        · intro h
          by_cases hxc : x.val ≤ c.val
          · exact Or.inl ⟨h.1.1,hPL x h.1.2 hxc⟩
          · have hdx : d.val < x.val := lt_of_not_ge (fun he => h.2 ⟨lt_of_not_ge hxc,he⟩)
            exact Or.inr ⟨hQR x h.1.1 hdx,h.1.2⟩
    · refine ⟨{W a b},?_,?_,?_⟩
      · intro B hB
        exact (Finset.mem_singleton.mp hB) ▸ hmem _ _
      · simp
      · ext x
        constructor
        · intro h
          obtain ⟨B,hB,hx⟩ := mem_iUnion₂.mp h
          rw [Finset.mem_singleton.mp hB] at hx
          exact ⟨hx,fun h' => hcd (h'.1.le.trans h'.2)⟩
        · intro h
          exact mem_iUnion₂.mpr ⟨W a b,Finset.mem_singleton_self _,h.1⟩
  · simp
  · intro K U hK hU hKU
    choose f hfR hfI hfU using fun x : K => exists_low_window_local D hD hU x (hKU x.property)
    have hCover : K ⊆ ⋃ x : K, interior (f x).carrier := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,hfI _⟩
    obtain ⟨s,hs⟩ := hK.elim_finite_subcover _ (fun _ => isOpen_interior) hCover
    refine ⟨s.image f,?_,?_,?_⟩
    · intro B hB
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hB
      exact hfR x
    · intro x hx
      obtain ⟨b,h⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨hb,hbx⟩ := mem_iUnion.mp h
      apply interior_mono _ hbx
      intro y hy
      exact mem_iUnion₂.mpr ⟨f b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,hy⟩
    · intro x hx
      obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hB
      exact hfU b hxB

private theorem lowHalfOpenWindow_count (D : Set ℝ) (a b : availableEndpoints D)
    (ξ : PointMeasure E) :
    ξ.count E (lowHalfOpenWindow D a b) =
      ξ.count E (lowPrefixWindow b.val (endpoint_lt D b)) -
        ξ.count E (lowPrefixWindow a.val (endpoint_lt D a)) := by
  let A := lowPrefixWindow a.val (endpoint_lt D a)
  let B := lowPrefixWindow b.val (endpoint_lt D b)
  let W := lowHalfOpenWindow D a b
  change ξ.count E W = ξ.count E B - ξ.count E A
  have hDiff : W.carrier = B.carrier \ A.carrier := by
    ext x
    change (a.val < x.val ∧ x.val ≤ b.val) ↔ x.val ≤ b.val ∧ ¬x.val ≤ a.val
    rw [not_le]
    exact and_comm
  by_cases h : a.val ≤ b.val
  · have hsub : A.carrier ⊆ B.carrier := fun _ hx => (show _ ≤ a.val from hx).trans h
    have he := measure_sdiff_add_inter (μ := ξ.toMeasure) B.carrier A.measurableSet
    rw [←hDiff,inter_eq_right.mpr hsub] at he
    simp only [PointMeasure.count_spec] at he
    apply Nat.eq_sub_of_add_eq
    apply Nat.cast_injective (R := ℝ≥0∞)
    rw [Nat.cast_add]
    exact he
  · have hsub : B.carrier ⊆ A.carrier :=
      fun _ hx => (show _ ≤ b.val from hx).trans (le_of_not_ge h)
    have hle : ξ.count E B ≤ ξ.count E A := by
      have hmu := measure_mono (μ := ξ.toMeasure) hsub
      rw [PointMeasure.count_spec,PointMeasure.count_spec] at hmu
      exact_mod_cast hmu
    rw [Nat.sub_eq_zero_of_le hle]
    have he : ξ.toMeasure W.carrier = 0 := by rw [hDiff,sdiff_eq_empty.mpr hsub,measure_empty]
    rw [PointMeasure.count_spec] at he
    exact_mod_cast he

private def positiveEndpoints (D : Set ℝ) : Set ℝ := D ∩ Ioo 0 (1/4)

private def lowPrefixFamily (D : Set ℝ) : Set (RelCompactBorelWindow E) :=
  range (fun t : positiveEndpoints D => lowPrefixWindow t.val t.property.2.2)

private theorem lowPrefixFamily_countable (D : Set ℝ) (hD : D.Countable) :
    (lowPrefixFamily D).Countable := by
  let : Countable (positiveEndpoints D) := (hD.mono inter_subset_left).to_subtype
  exact countable_range _

private theorem lowPrefix_to_vague_continuous (D : Set ℝ) (hDc : D.Countable)
    (hD : Dense D) : Continuous (countSpaceToVague E (lowPrefixFamily D)) := by
  let : Countable (lowPrefixFamily D) := (lowPrefixFamily_countable D hDc).to_subtype
  apply pointMeasure_continuous_of_basis_counts (lowWindowFamily_is_basis D hDc hD)
  rintro _ ⟨⟨a,b⟩,rfl⟩
  have hPrefix (t : availableEndpoints D) : Continuous
      (fun ξ : PointMeasureCountSpace E (lowPrefixFamily D) =>
        (countSpaceToVague E (lowPrefixFamily D) ξ).count E
          (lowPrefixWindow t.val (endpoint_lt D t))) := by
    rcases t.property with h|h
    · have hz : (lowPrefixWindow t.val (endpoint_lt D t)).carrier = ∅ := by
        ext x
        change x.val ≤ t.val ↔ False
        rw [mem_singleton_iff.mp h]
        exact ⟨fun hle => by linarith [x.property.1],False.elim⟩
      have hc (ξ : PointMeasureCountSpace E (lowPrefixFamily D)) :
          (countSpaceToVague E (lowPrefixFamily D) ξ).count E
            (lowPrefixWindow t.val (endpoint_lt D t)) = 0 := by
        apply Nat.cast_injective (R := ℝ≥0∞)
        rw [←PointMeasure.count_spec,hz,measure_empty,Nat.cast_zero]
      simpa only [hc] using (continuous_const :
        Continuous (fun _ : PointMeasureCountSpace E (lowPrefixFamily D) => (0 : ℕ)))
    · have ht : lowPrefixWindow t.val (endpoint_lt D t) ∈ lowPrefixFamily D :=
        ⟨⟨t.val,h⟩,rfl⟩
      exact continuous_countSpaceCount E (lowPrefixFamily D) ⟨_,ht⟩
  simp_rw [lowHalfOpenWindow_count]
  exact (continuous_of_discreteTopology : Continuous (fun p : ℕ × ℕ => p.1 - p.2)).comp
    ((hPrefix b).prodMk (hPrefix a))

/-- Kallenberg's continuity-window criterion on the original `[0, 1/4)`
source, retaining the atom at zero and the original varying probability spaces. -/
theorem closed_prefix_joint_law : WP.V5.Stage1.PrefixLawCandidate.closedPrefixJointLawCriterion.{u} := by
  intro Ω ms μ Ξ hprob hΞ Q hCounts
  obtain ⟨D,hDc,hD,hNull⟩ := exists_dense_continuity_endpoints Q
  let R := lowPrefixFamily D
  let : Countable R := (lowPrefixFamily_countable D hDc).to_subtype
  let Xc : (n : ℕ) → Ω n → PointMeasureCountSpace E R :=
    fun n ω => countSpaceOfVague E R (Ξ n ω)
  let Qc : ProbabilityMeasure (PointMeasureCountSpace E R) := Q.map (countSpaceOfVague E R)
  have hm := measurable_countSpaceOfVague E R
  have hXc : ∀ᶠ n in atTop, AEMeasurable (Xc n) (μ n) :=
    hΞ.mono (fun n hn => hm.comp_aemeasurable hn)
  have hCoord : ∀ d (b : Fin d → R),
      LawConverges μ (fun n ω i => countSpaceCoordinates E R (Xc n ω) (b i)) Qc
        (fun ξ i => countSpaceCoordinates E R ξ (b i)) := by
    intro d b
    choose t ht using fun i => (b i).property
    have hN (i : Fin d) :
        ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)),
          ξ.toMeasure {⟨(t i).val,⟨(t i).property.2.1.le,(t i).property.2.2⟩⟩} = 0 :=
      hNull ⟨(t i).val,⟨(t i).property.2.1.le,(t i).property.2.2⟩⟩ (t i).property.1
    have h := hCounts d (fun i => ⟨(t i).val,(t i).property.2⟩) hN
    intro f
    have hf : Measurable (fun ξ : PointMeasureCountSpace E R =>
        f (fun i => countSpaceCoordinates E R ξ (b i))) :=
      f.continuous.measurable.comp
        (continuous_pi (fun i => (continuous_apply (b i)).comp
          (continuous_countSpaceCoordinates E R))).measurable
    have hEq : (∫ ξ, f (fun i => countSpaceCoordinates E R ξ (b i)) ∂(Qc : Measure _)) =
        ∫ ξ : PointMeasure E, f (fun i => ξ.count E (b i).val) ∂(Q : Measure (PointMeasure E)) :=
      integral_map hm.aemeasurable hf.aestronglyMeasurable
    rw [hEq]
    simp only [Xc,countSpaceCoordinates_ofVague]
    have hW (i : Fin d) : lowPrefixWindow (t i).val (t i).property.2.2 = (b i).val := ht i
    simpa only [hW] using h f
  have hAux := lawConverges_of_eventually_finite_coordinates
    (countSpaceCoordinates_isInducing E R) μ Xc hprob hXc Qc hCoord
  have hc := lowPrefix_to_vague_continuous D hDc hD
  have hMap := lawConverges_continuous_map μ Xc Qc id hAux (countSpaceToVague E R) hc
  intro f
  have hEq : (∫ ξ, f (countSpaceToVague E R ξ) ∂(Qc : Measure _)) =
      ∫ ξ, f ξ ∂(Q : Measure _) :=
    integral_map hm.aemeasurable (f.continuous.comp hc).measurable.aestronglyMeasurable
  simpa only [id_eq,Xc,countSpaceToVague_ofVague,hEq] using hMap f

end WP.Probability.LowEnergyPrefixLaw
