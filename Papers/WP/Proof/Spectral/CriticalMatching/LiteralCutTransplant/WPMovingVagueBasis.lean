import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingDeficitWindow
import Papers.WP.Proof.Probability.PointMeasureCountConvergence
import Papers.WP.Proof.Probability.FactorialMomentsZero
import Mathlib.Topology.Instances.Rat

/-! A countable continuity semiring of the original positive deficit bins.
Its windows stay away from zero in the native vague topology of (16.4). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open Set MeasureTheory Filter WP.Probability
open scoped ENNReal NNReal Topology

namespace WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Spectral.HeckeScalarProof

private abbrev PositiveRat := {q : ℚ // 0<q}

private theorem positive_rat_cast (a : PositiveRat) : 0<(a.val:ℝ) := by exact_mod_cast a.property

private def rationalWindow (a : PositiveRat) (b : ℚ) : RelCompactBorelWindow EdgeDeficit :=
  movingDeficitWindow (a.val:ℝ) (b:ℝ) (positive_rat_cast a)

def movingDeficitRationalWindows : Set (RelCompactBorelWindow EdgeDeficit) :=
  Set.range (fun p : PositiveRat × ℚ => rationalWindow p.1 p.2)

@[simp] private theorem mem_rationalWindow {a : PositiveRat} {b : ℚ} {x : EdgeDeficit} :
    x ∈ (rationalWindow a b).carrier ↔ (a.val:ℝ) ≤ x.val ∧ x.val < (b:ℝ) := Iff.rfl

private theorem window_empty_of_ge (a : PositiveRat) (b : ℚ) (h : b≤a.val) :
    (rationalWindow a b).carrier = ∅ := by
  have h' : (b:ℝ) ≤ a.val := by exact_mod_cast h
  ext x
  simp only [mem_rationalWindow,mem_empty_iff_false,iff_false,not_and]
  intro hx
  exact (h'.trans hx).not_gt

private def maxEndpoint (a b : PositiveRat) : PositiveRat :=
  ⟨max a.val b.val, a.property.trans_le (le_max_left _ _)⟩

private theorem rationalWindow_inter (a c : PositiveRat) (b d : ℚ) :
    (rationalWindow (maxEndpoint a c) (min b d)).carrier =
      (rationalWindow a b).carrier ∩ (rationalWindow c d).carrier := by
  ext x
  simp only [mem_inter_iff,mem_rationalWindow,maxEndpoint,Rat.cast_max,Rat.cast_min,max_le_iff,lt_min_iff]
  tauto

private theorem rationalWindow_diff (a c d : PositiveRat) (b : ℚ) (hcd : c.val≤d.val) :
    (rationalWindow a b).carrier \ (rationalWindow c d.val).carrier =
      (rationalWindow a (min b c.val)).carrier ∪ (rationalWindow (maxEndpoint a d) b).carrier := by
  have hcd' : (c.val:ℝ) ≤ d.val := by exact_mod_cast hcd
  ext x
  simp only [Set.mem_sdiff,mem_union,mem_rationalWindow,maxEndpoint,Rat.cast_min,Rat.cast_max,lt_min_iff,max_le_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩,hn⟩
    by_cases hc : x.val<(c.val:ℝ)
    · exact Or.inl ⟨ha,hb,hc⟩
    · exact Or.inr ⟨⟨ha,not_lt.mp (fun hd => hn ⟨not_lt.mp hc,hd⟩)⟩,hb⟩
  · rintro (⟨ha,hb,hc⟩ | ⟨⟨ha,hd⟩,hb⟩)
    · exact ⟨⟨ha,hb⟩,fun h => hc.not_ge h.1⟩
    · exact ⟨⟨ha,hb⟩,fun h => h.2.not_ge hd⟩

private theorem rationalWindow_diff_disjoint (a c d : PositiveRat) (b : ℚ) (hcd : c.val≤d.val) :
    Disjoint (rationalWindow a (min b c.val)).carrier (rationalWindow (maxEndpoint a d) b).carrier := by
  have hcd' : (c.val:ℝ) ≤ d.val := by exact_mod_cast hcd
  apply Set.disjoint_left.mpr
  intro x hx hy
  simp only [mem_rationalWindow,maxEndpoint,Rat.cast_min,Rat.cast_max,lt_min_iff,max_le_iff] at hx hy
  exact hx.2.2.not_ge (hcd'.trans hy.1.2)

private theorem movingEdgeIntensity_singleton (x : EdgeDeficit) : movingEdgeIntensity {x}=0 := by
  have hEmb : MeasurableEmbedding (Subtype.val : EdgeDeficit → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have h0 : ((volume : Measure ℝ).comap (Subtype.val : EdgeDeficit → ℝ)) {x}=0 := by
    rw [hEmb.comap_apply,Set.image_singleton]
    exact measure_singleton _
  rw [movingEdgeIntensity,withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr h0,lintegral_zero_measure]

/-- Every positive half-open moving bin is an intensity-continuity set. -/
theorem movingDeficitWindow_frontier_null (a b : ℝ) (ha : 0<a) :
    movingEdgeIntensity (frontier (movingDeficitWindow a b ha).carrier) = 0 := by
  by_cases hab : a<b
  · change movingEdgeIntensity (frontier ((Subtype.val : EdgeDeficit → ℝ) ⁻¹' Ico a b)) = 0
    apply measure_mono_null (continuous_subtype_val.frontier_preimage_subset _)
    rw [frontier_Ico hab]
    change movingEdgeIntensity ((Subtype.val : EdgeDeficit → ℝ) ⁻¹' ({a} ∪ {b})) = 0
    rw [preimage_union]
    apply measure_union_null
    · let x : EdgeDeficit := ⟨a,ha⟩
      have ex : (Subtype.val : EdgeDeficit → ℝ) ⁻¹' {a} = {x} := by
        ext y
        exact ⟨fun hy => Subtype.ext hy,fun h => congrArg Subtype.val h⟩
      rw [ex]
      exact movingEdgeIntensity_singleton x
    · let x : EdgeDeficit := ⟨b,ha.trans hab⟩
      have ex : (Subtype.val : EdgeDeficit → ℝ) ⁻¹' {b} = {x} := by
        ext y
        exact ⟨fun hy => Subtype.ext hy,fun h => congrArg Subtype.val h⟩
      rw [ex]
      exact movingEdgeIntensity_singleton x
  · have he : (movingDeficitWindow a b ha).carrier = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hab (hx.1.trans_lt hx.2)
    rw [he,frontier_empty,measure_empty]

private theorem rationalWindow_continuity (a : PositiveRat) (b : ℚ) :
    movingEdgeIntensity (frontier (rationalWindow a b).carrier) = 0 :=
  movingDeficitWindow_frontier_null a.val b (positive_rat_cast a)

private theorem exists_rationalWindow (U : Set EdgeDeficit) (hU : IsOpen U)
    (x : EdgeDeficit) (hx : x∈U) :
    ∃ a b, x∈interior (rationalWindow a b).carrier ∧ (rationalWindow a b).carrier⊆U := by
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨a,ha₀,hax⟩ := exists_rat_btwn (max_lt x.property (show x.val-ε<x.val by linarith))
  obtain ⟨b,hxb,hbε⟩ := exists_rat_btwn (show x.val<x.val+ε by linarith)
  let a' : PositiveRat := ⟨a,by exact_mod_cast (le_max_left 0 (x.val-ε)).trans_lt ha₀⟩
  refine ⟨a',b,?_ ,?_⟩
  · apply (isOpen_Ioo.preimage continuous_subtype_val).subset_interior_iff.mpr ?_ ⟨hax,hxb⟩
    intro y hy
    exact ⟨hy.1.le,hy.2⟩
  · intro y hy
    apply hBall
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
    have hl : x.val-ε<(a:ℝ) := (le_max_right 0 _).trans_lt ha₀
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

/-- Actual positive half-open windows form a continuity semiring for the
printed moving spectral intensity, on $(0,\infty)$ itself. -/
theorem movingDeficitRationalWindows_basis : ContinuityWindowBasis EdgeDeficit movingEdgeIntensity movingDeficitRationalWindows := by
  classical
  refine ⟨Set.countable_range _,?_,?_,?_,?_,?_⟩
  · let a : PositiveRat := ⟨1,one_pos⟩
    exact ⟨rationalWindow a 1,⟨(a,1),rfl⟩,window_empty_of_ge a 1 le_rfl⟩
  · rintro A ⟨⟨a,b⟩,rfl⟩ B ⟨⟨c,d⟩,rfl⟩
    exact ⟨_,⟨(maxEndpoint a c,min b d),rfl⟩,rationalWindow_inter a c b d⟩
  · rintro A ⟨⟨a,b⟩,rfl⟩ B ⟨⟨c,d⟩,rfl⟩
    by_cases hcd : c.val ≤ d
    · let d' : PositiveRat := ⟨d,c.property.trans_le hcd⟩
      let L := rationalWindow a (min b c.val)
      let R := rationalWindow (maxEndpoint a d') b
      refine ⟨{L,R},?_,?_,?_⟩
      · intro C hc
        simp only [Finset.mem_insert,Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨(a,min b c.val),rfl⟩
        · exact ⟨(maxEndpoint a d',b),rfl⟩
      · intro C hc D hd hne
        simp only [Finset.mem_insert,Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact False.elim (hne rfl)
        · exact rationalWindow_diff_disjoint a c d' b hcd
        · exact (rationalWindow_diff_disjoint a c d' b hcd).symm
        · exact False.elim (hne rfl)
      · rw [rationalWindow_diff a c d' b hcd]
        ext x
        simp [L,R]
    · refine ⟨{rationalWindow a b},?_,?_,?_⟩
      · intro D hD
        rw [Finset.mem_singleton.mp hD]
        exact ⟨(a,b),rfl⟩
      · intro C hc D hd hne
        exact False.elim (hne ((Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hd).symm))
      · rw [window_empty_of_ge c d (le_of_not_ge hcd),sdiff_empty]
        simp
  · rintro B ⟨⟨a,b⟩,rfl⟩
    exact rationalWindow_continuity a b
  · intro K U hK hU hKU
    let I := {p : PositiveRat × ℚ // (rationalWindow p.1 p.2).carrier⊆U}
    let W (i : I) := rationalWindow i.val.1 i.val.2
    have hcover : K⊆⋃ i : I,interior (W i).carrier := by
      intro x hx
      obtain ⟨a,b,hi,hsub⟩ := exists_rationalWindow U hU x (hKU hx)
      exact mem_iUnion.mpr ⟨⟨(a,b),hsub⟩,hi⟩
    obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun i : I => interior (W i).carrier)
      (fun _ => isOpen_interior) hcover
    refine ⟨s.image W,?_,?_,?_⟩
    · intro B hB
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
      exact ⟨i.val,rfl⟩
    · intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs hx)
      exact interior_mono (subset_biUnion_of_mem (Finset.mem_image.mpr ⟨i,hi,rfl⟩)) hxi
    · intro x hx
      obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
      exact i.property hxB

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
  (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
  (n : ℕ → ℕ)

private theorem add_empty_bin_laws
    (hStrict : ∀ (d : ℕ) (a b : Fin d→ℝ) (ha : ∀ i,0<a i),
      (∀ i,a i<b i) →
      let bins (i : Fin d) := movingDeficitWindow (a i) (b i) (ha i)
      DisjointWindows EdgeDeficit bins →
      LawConverges (fun g => wpProbability G g (n g))
        (fun g X => windowCountVector EdgeDeficit bins (movingSourceDeficitPoint hG Q g (n g) X))
        (productPoissonMeasure (windowRates EdgeDeficit movingEdgeIntensity bins)) id) :
    ∀ (d : ℕ) (a b : Fin d→ℝ) (ha : ∀ i,0<a i),
      let bins (i : Fin d) := movingDeficitWindow (a i) (b i) (ha i)
      DisjointWindows EdgeDeficit bins →
      LawConverges (fun g => wpProbability G g (n g))
        (fun g X => windowCountVector EdgeDeficit bins (movingSourceDeficitPoint hG Q g (n g) X))
        (productPoissonMeasure (windowRates EdgeDeficit movingEdgeIntensity bins)) id := by
  intro d
  induction d with
  | zero =>
    intro a b ha
    dsimp only
    intro hdis
    exact hStrict 0 a b ha (fun i => i.elim0) hdis
  | succ d ih =>
    intro a b ha
    dsimp only
    intro hdis
    by_cases hb : ∀ i,a i<b i
    · exact hStrict (d+1) a b ha hb hdis
    · obtain ⟨i,hi⟩ := not_forall.mp hb
      let bins (j : Fin (d+1)) := movingDeficitWindow (a j) (b j) (ha j)
      let rates := windowRates EdgeDeficit movingEdgeIntensity bins
      have hempty : (bins i).carrier = ∅ := by
        ext x
        change (a i≤x.val ∧ x.val < b i) ↔ x∈(∅:Set EdgeDeficit)
        simp only [mem_empty_iff_false,iff_false,not_and]
        intro hx
        exact fun hy => hi (hx.trans_lt hy)
      have hrate : rates i=0 := by simp [rates,windowRates,hempty]
      have hn : DisjointWindows EdgeDeficit (bins ∘ i.succAbove) := by
        intro j k hjk
        exact hdis (i.succAbove_right_injective.ne hjk)
      have hRest := ih (a ∘ i.succAbove) (b ∘ i.succAbove) (fun j => ha (i.succAbove j)) hn
      let insert (z : Fin d→ℕ) : Fin (d+1)→ℕ := i.insertNth 0 z
      have hC : Continuous insert := continuous_const.finInsertNth i continuous_id
      have he (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) :
          insert (windowCountVector EdgeDeficit (bins∘i.succAbove) (movingSourceDeficitPoint hG Q g (n g) X)) =
            windowCountVector EdgeDeficit bins (movingSourceDeficitPoint hG Q g (n g) X) := by
        apply Fin.insertNth_eq_iff.mpr
        refine ⟨?_,rfl⟩
        exact (PointMeasure.count_empty _ _ hempty).symm
      intro f
      have ht := lawConverges_continuous_map (fun g => wpProbability G g (n g)) _ _ id hRest insert hC f
      change Tendsto (fun g => ∫ X, f (insert (windowCountVector EdgeDeficit (bins∘i.succAbove)
        (movingSourceDeficitPoint hG Q g (n g) X))) ∂wpProbability G g (n g)) atTop
          (𝓝 (∫ z, f (insert z) ∂productPoissonMeasure (fun j => rates (i.succAbove j)))) at ht
      change Tendsto (fun g => ∫ X, f (windowCountVector EdgeDeficit bins
        (movingSourceDeficitPoint hG Q g (n g) X)) ∂wpProbability G g (n g)) atTop
          (𝓝 (∫ z, f z ∂productPoissonMeasure rates))
      rw [←productPoissonMeasure_insert_zero rates i hrate,
        integral_map hC.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      simpa only [he] using ht

/-- Disjoint original half-open spectral bin laws imply the source point
process convergence in the genuine vague topology of (16.4). There is
no auxiliary point measure, compact truncation or topology premise. -/
theorem wp_actual_moving_edge_vague_of_interval_laws
    (hIntervals : ∀ (d : ℕ) (a b : Fin d→ℝ) (ha : ∀ i,0<a i),
      (∀ i,a i<b i) →
      let bins (i : Fin d) := movingDeficitWindow (a i) (b i) (ha i)
      DisjointWindows EdgeDeficit bins →
      LawConverges (fun g => wpProbability G g (n g))
        (fun g X => windowCountVector EdgeDeficit bins (movingSourceDeficitPoint hG Q g (n g) X))
        (productPoissonMeasure (windowRates EdgeDeficit movingEdgeIntensity bins)) id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id := by
  have hp : ∀ᶠ g in atTop, IsProbabilityMeasure (wpProbability G g (n g)) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hm : ∀ᶠ g in atTop, AEMeasurable (movingSourceDeficitPoint hG Q g (n g)) (wpProbability G g (n g)) :=
    Eventually.of_forall (fun g => (movingSourceDeficitPoint_measurable hG Q g (n g)).aemeasurable)
  apply pointMeasure_vague_of_semiring_count_laws_proved EdgeDeficit _ _ hp hm movingEdgeIntensity
    movingDeficitRationalWindows movingDeficitRationalWindows_basis movingEdgePoissonLaw movingEdgePoissonLaw_isPoisson
  intro d bins hBins hdis
  choose a ha using hBins
  have hB : bins = fun i => movingDeficitWindow ((a i).1.val:ℝ) ((a i).2:ℝ) (positive_rat_cast (a i).1) :=
    funext (fun i => (ha i).symm)
  rw [hB] at hdis ⊢
  exact add_empty_bin_laws hG Q n hIntervals d (fun i => ((a i).1.val:ℝ))
    (fun i => ((a i).2:ℝ)) (fun i => positive_rat_cast (a i).1) hdis

end WP.V5.Stage1.LiteralCutTransplant
