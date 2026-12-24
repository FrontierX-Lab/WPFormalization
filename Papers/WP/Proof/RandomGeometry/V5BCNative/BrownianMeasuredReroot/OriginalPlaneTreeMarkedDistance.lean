import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRankDistanceLimit

/-! Carry the original first-visit rank and its graph distance alongside
the three continuous coordinates, retaining their exact finite joint law. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge

private abbrev Path := C(I, ℝ)
private abbrev Distances := C(I × I, ℝ)
private abbrev Triple := (Path × Path) × Distances
private abbrev Data := (Triple × I) × ℝ

def markedData (n : ℕ) (q : PlaneLabelledTree (n + 1)) (i : Fin (n + 1 + 2)) : Data :=
  ((planeTriple (Nat.succ_pos n) q, rankTime (n + 2) i),
    scale (n + 1) * pointIndexDistance (Nat.succ_pos n) q i)

theorem markedData_limit {m : ℕ → ℕ} {q : ∀ n, PlaneLabelledTree (m n + 1)}
    {i : ∀ n, Fin (m n + 1 + 2)} {p : Data}
    (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun n => markedData (m n) (q n) (i n)) atTop (𝓝 p)) (ht : p.1.2 ≠ 0) :
    p.2 = p.1.1.2 (0, p.1.2) := by
  let t (n : ℕ) := visitTime (Nat.succ_pos (m n)) (q n) (i n)
  let s (n : ℕ) := rankTime (m n + 2) (i n)
  have hx : Tendsto (fun n => centeredShapePath (q n).1) atTop (𝓝 p.1.1.1.1) :=
    hp.fst_nhds.fst_nhds.fst_nhds.fst_nhds
  have hd : Tendsto (fun n => distancePath (Nat.succ_pos (m n)) (q n)) atTop (𝓝 p.1.1.2) :=
    hp.fst_nhds.fst_nhds.snd_nhds
  have hs : Tendsto s atTop (𝓝 p.1.2) := hp.fst_nhds.snd_nhds
  have h₁ : Tendsto (fun n => OddBridge.ratio (m n + 1)) atTop (𝓝 0) :=
    tendsto_ratio.comp ((tendsto_add_atTop_nat 1).comp hm)
  have h₂ : Tendsto (fun n => 1 / (((m n + 1 : ℕ) : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_nat 2).comp hm)
    refine h.congr (fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h₃ := (((h₁.const_mul 2).mul (hx.norm.add (h₁.const_mul 3))).add h₂)
  simp only [mul_zero, zero_mul, zero_add] at h₃
  have hgap : Tendsto (fun n => dist (t n) (s n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => visitTime_gap _ _ _) h₃
  have ht' : Tendsto t atTop (𝓝 p.1.2) := hs.congr_dist (by
    simpa only [dist_comm] using hgap)
  have htime := (tendsto_const_nhds (x := (0 : I))).prodMk_nhds ht'
  have hread : Tendsto (fun n => distancePath (Nat.succ_pos (m n)) (q n) (0, t n)) atTop
      (𝓝 (p.1.1.2 (0, p.1.2))) := continuous_eval.continuousAt.tendsto.comp
    (hd.prodMk_nhds htime)
  refine tendsto_nhds_unique hp.snd_nhds (hread.congr' ?_)
  have hne : ∀ᶠ y in 𝓝 p.1.2, y ≠ 0 :=
    ((isOpen_ne_fun continuous_id continuous_const).mem_nhds ht)
  filter_upwards [hs.eventually hne] with n hn
  have hi : i n ≠ 0 := by
    intro he
    apply hn
    unfold s
    rw [he]
    exact Subtype.ext (by simp [rankTime])
  exact (rank_read _ _ _ hi).symm

def markedPMF (n : ℕ) : PMF Data :=
  (uniformPlaneLabelledTree (n + 1)).bind fun q =>
    (PMF.uniformOfFintype (Fin (n + 1 + 2))).map (markedData n q)

def markedLaw (n : ℕ) : ProbabilityMeasure Data :=
  ⟨(markedPMF n).toMeasure, inferInstance⟩

theorem markedLaw_snd (n : ℕ) :
    (markedLaw n).map Prod.snd = zeroRankLaw (scale (n + 1)) n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, zeroRankLaw]
  change (markedPMF n).toMeasure.map Prod.snd = (PMF.toMeasure _).map _
  rw [PMF.toMeasure_map _ _ measurable_snd, PMF.toMeasure_map _ _ (measurable_of_countable _),
    markedPMF, PMF.map_bind, PMF.map_bind]
  simp_rw [PMF.map_comp]
  rfl

private theorem independent {A B : Type} [Finite A] [Finite B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (p : PMF A) (q : PMF B) :
    (p.bind (fun a => q.map (Prod.mk a))).toMeasure = p.toMeasure.prod q.toMeasure := by
  ext s hs : 1
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.prod_apply hs, lintegral_countable']
  refine tsum_congr fun a => ?_
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hs,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

theorem markedLaw_fst (n : ℕ) :
    (markedLaw n).map Prod.fst = (planeTripleLaw n).prod (rankTimeLaw (n + 2)) := by
  let A := PlaneLabelledTree (n + 1)
  let B := Fin (n + 1 + 2)
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let p := uniformPlaneLabelledTree (n + 1)
  let q := PMF.uniformOfFintype B
  let f : A → Triple := planeTriple (Nat.succ_pos n)
  let g : B → I := rankTime (n + 2)
  have hf := measurable_of_countable f
  have hg := measurable_of_countable g
  apply ProbabilityMeasure.toMeasure_injective
  change (markedPMF n).toMeasure.map Prod.fst = (p.map f).toMeasure.prod (q.map g).toMeasure
  rw [← PMF.toMeasure_map _ _ hf, ← PMF.toMeasure_map _ _ hg,
    Measure.map_prod_map _ _ hf hg, ← independent,
    PMF.toMeasure_map _ _ (hf.prodMap hg), PMF.toMeasure_map _ _ measurable_fst,
    markedPMF, PMF.map_bind, PMF.map_bind]
  simp_rw [PMF.map_comp]
  rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
