import Papers.WP.Proof.Geometry.PointedSamplingSupport

/-! Matching two full sequences from their finite rooted distance laws. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter ProbabilityTheory TopologicalSpace Function
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace WP.V5.MeasuredGeometry.Sampling

def prefixMatrix (X : PolishPointedProbability) (k : ℕ) (p : ℕ → Support X) : SampledMatrix k :=
  finiteSampleMatrix X k (samplePrefix X k p)

theorem originalMatrix_continuous (X : PolishPointedProbability) (k : ℕ) :
    Continuous (finiteSampleMatrix X k) := by
  apply continuous_pi
  rintro ⟨a,b⟩
  cases a <;> cases b <;> simp only [finiteSampleMatrix, Option.elim_none, Option.elim_some]
  all_goals fun_prop

theorem prefixMatrix_continuous (X : PolishPointedProbability) (k : ℕ) :
    Continuous (prefixMatrix X k) :=
  (originalMatrix_continuous X k).comp (samplePrefix_continuous X k)

theorem prefixMatrix_law (X : PolishPointedProbability) (k : ℕ) :
    (supportSequences X).map (prefixMatrix X k) = finiteSampleLaw X k := by
  rw [finiteSampleLaw, ← samplePrefix_law,
    Measure.map_map (originalMatrix_continuous X k).measurable
      (samplePrefix_continuous X k).measurable]
  rfl

def augmented (X : PolishPointedProbability) (p : ℕ → Support X) (a : Option ℕ) :
    Support X := a.elim (base X) p

theorem prefixMatrix_eval (X : PolishPointedProbability) (k : ℕ) (p : ℕ → Support X)
    (a b : Option (Fin k)) :
    prefixMatrix X k p (a,b) =
      dist (augmented X p (a.map Fin.val)) (augmented X p (b.map Fin.val)) := by
  cases a <;> cases b <;> rfl

private theorem prefixMatrix_nested {X Y : PolishPointedProbability} {k : ℕ}
    {p : ℕ → Support X} {q : ℕ → Support Y}
    (h : prefixMatrix X (k + 1) p = prefixMatrix Y (k + 1) q) :
    prefixMatrix X k p = prefixMatrix Y k q := by
  funext z
  rcases z with ⟨a,b⟩
  have he := congrFun h (a.map Fin.castSucc,b.map Fin.castSucc)
  cases a <;> cases b <;> exact he

private theorem half_inter {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [TopologicalSpace A] [TopologicalSpace E] [BorelSpace E] [T2Space E]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Set A) (D : Set B) (hc : IsCompact C)
    (hC : (2 : ℝ≥0∞)⁻¹ < μ C) (hD : (2 : ℝ≥0∞)⁻¹ < ν D)
    {f : A → E} {g : B → E} (hf : Continuous f) (hm : Measurable f) (hg : Measurable g)
    (h : μ.map f = ν.map g) :
    ∃ x ∈ C, ∃ y ∈ D, f x = g y := by
  have hs := (hc.image hf).measurableSet
  have hpre := hC.trans_le (Measure.le_map_apply_image hm.aemeasurable C)
  rw [h,Measure.map_apply hg hs] at hpre
  by_contra! hbad
  have hsub : D ⊆ (g ⁻¹' (f '' C))ᶜ := by
    rintro y hy ⟨x,hx,he⟩
    exact hbad x hx y hy he
  have hlt := ENNReal.add_lt_add hpre (hD.trans_le (measure_mono hsub))
  rw [prob_add_prob_compl (hg hs)] at hlt
  have he : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    simpa only [one_div] using ENNReal.add_halves 1
  exact (lt_irrefl _) (he ▸ hlt)

set_option maxHeartbeats 600000 in
-- The compact product retains the two distinct dependent support carriers.
theorem matching_sequences (X Y : PolishPointedProbability)
    (h : ∀ k, finiteSampleLaw X k = finiteSampleLaw Y k) :
    ∃ (p : ℕ → Support X) (q : ℕ → Support Y),
      Tendsto (empirical p) atTop (𝓝 (supportLaw X)) ∧
      Tendsto (empirical q) atTop (𝓝 (supportLaw Y)) ∧
      ∀ a b, dist (augmented X p a) (augmented X p b) =
        dist (augmented Y q a) (augmented Y q b) := by
  obtain ⟨C,hc,hC,hp⟩ := supportSamples_compact X
  obtain ⟨D,hd,hD,hq⟩ := supportSamples_compact Y
  let t (k : ℕ) := (C ×ˢ D) ∩ {z | prefixMatrix X k z.1 = prefixMatrix Y k z.2}
  have hclosed (k : ℕ) : IsClosed (t k) :=
    (hc.prod hd).isClosed.inter (isClosed_eq
      ((prefixMatrix_continuous X k).comp continuous_fst)
      ((prefixMatrix_continuous Y k).comp continuous_snd))
  have hne (k : ℕ) : (t k).Nonempty := by
    obtain ⟨p,hpc,q,hqd,he⟩ := half_inter (supportSequences X) (supportSequences Y) C D hc hC hD
      (prefixMatrix_continuous X k) (prefixMatrix_continuous X k).measurable
      (prefixMatrix_continuous Y k).measurable
      (by rw [prefixMatrix_law,prefixMatrix_law,h])
    exact ⟨(p,q),⟨hpc,hqd⟩,he⟩
  obtain ⟨⟨p,q⟩,hmem⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun _ _ hz => ⟨hz.1,prefixMatrix_nested hz.2⟩) hne
    ((hc.prod hd).of_isClosed_subset (hclosed 0) inter_subset_left) hclosed
  have hall : ∀ k, (p,q) ∈ t k := mem_iInter.mp hmem
  refine ⟨p,q,hp p (hall 0).1.1,hq q (hall 0).1.2,?_⟩
  intro a b
  let k := max (a.getD 0) (b.getD 0) + 1
  have ha : ∃ i : Option (Fin k), i.map Fin.val = a := by
    cases a with
    | none => exact ⟨none,rfl⟩
    | some i => exact ⟨some ⟨i,by simp only [k,Option.getD_some]; omega⟩,rfl⟩
  have hb : ∃ i : Option (Fin k), i.map Fin.val = b := by
    cases b with
    | none => exact ⟨none,rfl⟩
    | some i => exact ⟨some ⟨i,by simp only [k,Option.getD_some]; omega⟩,rfl⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rw [← hi,← hj, ← prefixMatrix_eval, ← prefixMatrix_eval]
  exact congrFun (show prefixMatrix X k p = prefixMatrix Y k q from (hall k).2) (i,j)

end WP.V5.MeasuredGeometry.Sampling
