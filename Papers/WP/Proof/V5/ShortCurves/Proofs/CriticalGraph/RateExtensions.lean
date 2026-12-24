import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalRaw.Complete
import Papers.WP.Proof.Critical.CutActualEstimate

noncomputable section
set_option maxHeartbeats 0
universe uu vv ww zz aa bb cc dd
namespace WP.V5.Stage1.CriticalGraph
open WP WP.External WP.Critical WP.Critical.CutGraphOrbits Finset MeasureTheory
open scoped Classical ENNReal

lemma critical_cut_partition_expectation_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{uu,vv} P) {H : HyperbolicCurveGeometry.{uu,vv,ww} G}
    (T : MulticurveTopology.{uu,vv,ww,zz} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      ∀ R : CutVertexPartition Q u v w,
      (∀ i, S.degree (R.oneVertex i) = 1) →
      (∀ i, S.degree (R.twoVertex i) = 2) →
      ∀ s : Finset (Orbits T S (g:=g) (n:=n)),
      (∀ o ∈ s, PartitionAdmissible S R (boundedAllocation T S o)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(g:ℝ)^(1-(w:ℝ)-(v:ℝ)/2)) := by

  obtain ⟨C₁,hC₁,G₁,he⟩ := WP.V5.Stage1.CriticalRaw.critical_cut_raw_majorant_proved G T MI k Q hk hQ A L hA hL
  obtain ⟨C₂,hC₂,G₂,hr⟩ := canonical_partition_gamma_rate k Q u v w hk hw A hA
  refine ⟨C₁*C₂,mul_pos hC₁ hC₂,max G₁ G₂,?_⟩
  intro g hg n hcritical S hS R h01 h02 s hs
  refine (he g (by omega) n hcritical S s (PartitionAdmissible S R) hs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have := mul_le_mul_of_nonneg_left (hr g (by omega) n hcritical S hS R h01 h02) hC₁.le
  convert this using 1 <;> ring

lemma critical_cut_marked_partition_expectation_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{uu,vv} P) {H : HyperbolicCurveGeometry.{uu,vv,ww} G}
    (T : MulticurveTopology.{uu,vv,ww,zz} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      ∀ R : CutVertexPartition Q u v w,
      (∀ i, S.degree (R.oneVertex i) = 1) →
      (∀ i, S.degree (R.twoVertex i) = 2) → ∀ i₀ : Fin u,
      ∀ s : Finset (Orbits T S (g:=g) (n:=n)),
      (∀ o ∈ s, PartitionAdmissible S R (boundedAllocation T S o) ∧
        3 ≤ cutCuspHistogram (boundedAllocation T S o).2 (R.oneVertex i₀)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(g:ℝ)^(1-(w:ℝ)-((v:ℝ)+1)/2)) := by

  obtain ⟨C₁,hC₁,G₁,he⟩ := WP.V5.Stage1.CriticalRaw.critical_cut_raw_majorant_proved G T MI k Q hk hQ A L hA hL
  obtain ⟨C₂,hC₂,G₂,hr⟩ := canonical_marked_partition_gamma_rate k Q u v w hk hw A hA
  refine ⟨C₁*C₂,mul_pos hC₁ hC₂,max G₁ G₂,?_⟩
  intro g hg n hcritical S hS R h01 h02 i₀ s hs
  refine (he g (by omega) n hcritical S s
    (fun a => PartitionAdmissible S R a ∧ 3 ≤ cutCuspHistogram a.2 (R.oneVertex i₀)) hs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have := mul_le_mul_of_nonneg_left (hr g (by omega) n hcritical S hS R h01 h02 i₀) hC₁.le
  convert this using 1 <;> ring

lemma critical_cut_all_partitions_expectation_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{uu,vv} P) {H : HyperbolicCurveGeometry.{uu,vv,ww} G}
    (T : MulticurveTopology.{uu,vv,ww,zz} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      ∀ s : Finset (Orbits T S (g:=g) (n:=n)),
      (∀ o ∈ s, HasPartition S u v w (boundedAllocation T S o)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(g:ℝ)^(1-(w:ℝ)-(v:ℝ)/2)) := by
  classical
  obtain ⟨C,hC,G₀,hr⟩ := critical_cut_partition_expectation_all_cusps G T MI k Q u v w hk hQ hw A L hA hL
  let d : ℝ := Fintype.card (CutVertexPartition Q u v w)+1
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d*C,mul_pos hd hC,G₀,?_⟩
  intro g hg n hcritical S hS s hs
  let f : Orbits T S (g:=g) (n:=n) → ℝ≥0∞ := fun o =>
    ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n
  have hc := cut_partition_sum_cover_bound s
    (fun R o => FitsPartition S R (boundedAllocation T S o)) hs f
    (C*(g:ℝ)^(1-(w:ℝ)-(v:ℝ)/2)) (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hb : ∀ R : CutVertexPartition Q u v w,
      (∑ o ∈ s.filter (fun o => FitsPartition S R (boundedAllocation T S o)), f o) ≤
        ENNReal.ofReal (C*(g:ℝ)^(1-(w:ℝ)-(v:ℝ)/2)) := by
    intro R
    by_cases hdeg : (∀ i, S.degree (R.oneVertex i)=1) ∧ (∀ i, S.degree (R.twoVertex i)=2)
    · exact hr g hg n hcritical S hS R hdeg.1 hdeg.2 _
        (fun o ho => (mem_filter.mp ho).2.2.2)
    · have he : s.filter (fun o => FitsPartition S R (boundedAllocation T S o))=∅ := by
        apply filter_eq_empty_iff.mpr
        intro o ho hfit
        exact hdeg ⟨hfit.1,hfit.2.1⟩
      simp only [he,sum_empty]
      exact bot_le
  have hc' := hc (fun b => by
    simpa only [mem_filter] using hb b)
  convert hc' using 1
  dsimp [d]
  ring

lemma critical_cut_all_marked_partitions_expectation_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{uu,vv} P) {H : HyperbolicCurveGeometry.{uu,vv,ww} G}
    (T : MulticurveTopology.{uu,vv,ww,zz} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      ∀ s : Finset (Orbits T S (g:=g) (n:=n)),
      (∀ o ∈ s, HasMarkedPartition S u v w (boundedAllocation T S o)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(g:ℝ)^(1-(w:ℝ)-((v:ℝ)+1)/2)) := by
  classical
  obtain ⟨C,hC,G₀,hr⟩ := critical_cut_marked_partition_expectation_all_cusps G T MI k Q u v w hk hQ hw A L hA hL
  let d : ℝ := Fintype.card (CutVertexPartition Q u v w × Fin u)+1
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d*C,mul_pos hd hC,G₀,?_⟩
  intro g hg n hcritical S hS s hs
  let f : Orbits T S (g:=g) (n:=n) → ℝ≥0∞ := fun o =>
    ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n
  have hc := cut_partition_sum_cover_bound s
    (fun (b : CutVertexPartition Q u v w × Fin u) o => FitsPartition S b.1 (boundedAllocation T S o) ∧
      3 ≤ cutCuspHistogram (boundedAllocation T S o).2 (b.1.oneVertex b.2)) hs f
    (C*(g:ℝ)^(1-(w:ℝ)-((v:ℝ)+1)/2)) (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hb : ∀ b : CutVertexPartition Q u v w × Fin u,
      (∑ o ∈ s.filter (fun o => FitsPartition S b.1 (boundedAllocation T S o) ∧
        3 ≤ cutCuspHistogram (boundedAllocation T S o).2 (b.1.oneVertex b.2)), f o) ≤
        ENNReal.ofReal (C*(g:ℝ)^(1-(w:ℝ)-((v:ℝ)+1)/2)) := by
    intro b
    by_cases hdeg : (∀ i, S.degree (b.1.oneVertex i)=1) ∧ (∀ i, S.degree (b.1.twoVertex i)=2)
    · exact hr g hg n hcritical S hS b.1 hdeg.1 hdeg.2 b.2 _
        (fun o ho => ⟨(mem_filter.mp ho).2.1.2.2,(mem_filter.mp ho).2.2⟩)
    · have he : s.filter (fun o => FitsPartition S b.1 (boundedAllocation T S o) ∧
          3 ≤ cutCuspHistogram (boundedAllocation T S o).2 (b.1.oneVertex b.2))=∅ := by
        apply filter_eq_empty_iff.mpr
        intro o ho hfit
        exact hdeg ⟨hfit.1.1,hfit.1.2.1⟩
      simp only [he,sum_empty]
      exact bot_le
  have hc' := hc (fun b => by
    convert hb b using 1
    congr 1
    ext o
    simp)
  convert hc' using 1
  dsimp [d]
  ring
theorem critical_cut_estimate_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{aa,bb} P) {H : HyperbolicCurveGeometry.{aa,bb,cc} G}
    (T : MulticurveTopology.{aa,bb,cc,dd} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      (∫⁻ X, cutPartitionCount T S (g:=g) (n:=n) u v w L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(g:ℝ)^(1-(w:ℝ)-(v:ℝ)/2)) := by
  classical
  by_cases hw : 1 ≤ w
  · obtain ⟨C,hC,G₀,hr⟩ := critical_cut_all_partitions_expectation_all_cusps G T MI k Q u v w hk hQ hw A L hA hL
    refine ⟨C,hC,G₀,?_⟩
    intro g hg n hcritical S hS
    unfold cutPartitionCount
    rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _ (cutLengthTest_measurable k L))]
    exact hr g hg n hcritical S hS _ (fun o ho =>
      actual_partition_canonical T S o ((mem_partitionOrbits T S u v w o).mp ho))
  · have hw0 : w=0 := by omega
    subst w
    refine ⟨1,by norm_num,k+2,?_⟩
    intro g hg n hcritical S hS
    simp only [cutPartitionCount,partitionOrbits_zero_stable T S u v hg,sum_empty,lintegral_zero]
    exact bot_le

/- The actual count with some designated (0,1) leaf receiving at least three
original cusps has the extra inverse-square-root factor of Lemma G.1. The
union over its finitely many possible designations gives a stronger bound. -/
@[blueprint "lem:critical-cuts"]
theorem critical_cut_marked_estimate_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{aa,bb} P) {H : HyperbolicCurveGeometry.{aa,bb,cc} G}
    (T : MulticurveTopology.{aa,bb,cc,dd} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      (∫⁻ X, cutMarkedPartitionCount T S (g:=g) (n:=n) u v w L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(g:ℝ)^(1-(w:ℝ)-((v:ℝ)+1)/2)) := by
  classical
  by_cases hw : 1 ≤ w
  · obtain ⟨C,hC,G₀,hr⟩ := critical_cut_all_marked_partitions_expectation_all_cusps G T MI k Q u v w hk hQ hw A L hA hL
    refine ⟨C,hC,G₀,?_⟩
    intro g hg n hcritical S hS
    unfold cutMarkedPartitionCount
    rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _ (cutLengthTest_measurable k L))]
    exact hr g hg n hcritical S hS _ (fun o ho =>
      actual_marked_partition_canonical T S o ((mem_markedPartitionOrbits T S u v w o).mp ho))
  · have hw0 : w=0 := by omega
    subst w
    refine ⟨1,by norm_num,k+2,?_⟩
    intro g hg n hcritical S hS
    simp only [cutMarkedPartitionCount,markedPartitionOrbits_zero_stable T S u v hg,sum_empty,lintegral_zero]
    exact bot_le
end WP.V5.Stage1.CriticalGraph
