import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalGraph.NumericPhi
import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalRaw.Complete
import Papers.WP.Proof.Critical.CutActualEstimate

noncomputable section
universe uu vv ww zz aa bb cc dd
namespace WP.V5.Stage1.CriticalGraph
open WP WP.External WP.Critical WP.Critical.CutGraphOrbits
open WP.V5.Task2.ShortCurves Finset MeasureTheory
open scoped Classical ENNReal

lemma canonical_partition_gamma_source_envelope (k Q u v w : ℕ)
    (hk : 1 ≤ k) (hw : 1 ≤ w) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      ∀ R : CutVertexPartition Q u v w,
      (∀ i, S.degree (R.oneVertex i) = 1) →
      (∀ i, S.degree (R.twoVertex i) = 2) →
      (∑ a ∈ (canonicalAllocations S g n).filter (PartitionAdmissible S R),
          allocationGamma S a)/Real.Gamma (complexity g n) ≤
        C*(complexity g n : ℝ)^((u : ℝ)-w+1)*
          unstableDiskCuspSeries (n/complexity g n)^u*
          unstableAnnulusCuspSeries (n/complexity g n)^v := by
  obtain ⟨C,hC,H₀,hbound⟩ := allocation_coeff_source_envelope u v w hw A hA
  refine ⟨C,hC,max H₀ (w+2),?_⟩
  intro g hg n hn S hS R h01 h02
  let s := (canonicalAllocations S g n).filter (PartitionAdmissible S R)
  have ha01 : ∀ a ∈ s, ∀ i, (a.1 (R.oneVertex i)).val=0 :=
    fun a ha => (mem_filter.mp ha).2.1
  have ha02 : ∀ a ∈ s, ∀ i, (a.1 (R.twoVertex i)).val=0 :=
    fun a ha => (mem_filter.mp ha).2.2.1
  have hstable : ∀ a ∈ s, ∀ i, Stable (a.1 (R.stableVertex i)).val
      (S.degree (R.stableVertex i)) := fun a ha => (mem_filter.mp ha).2.2.2
  have hs := canonical_stableGenera_spec S R (PartitionAdmissible S R) ha01 ha02 hstable
  have hmajor := (sum_allocationGamma_le_all_cusps S R s ha01 ha02).trans
    (R.gamma_sum_coefficient_majorant g k n (by omega) S.degree (S.degree_pos hk hS)
      S.sum_degree h01 h02 (s.image (stableGenera R)) hs)
  have hgg : g ≤ complexity g n := by unfold complexity; omega
  have hΓ : 0 < Real.Gamma (complexity g n) := by
    apply Real.Gamma_pos_of_pos
    exact_mod_cast (by unfold complexity; omega : 0 < complexity g n)
  have hn' : (n : ℝ) ≤ A*Real.sqrt (complexity g n) := hn.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hgg)) hA.le)
  have he := hbound (complexity g n) n (2*g-2+u-w) (by omega) hn'
    (by unfold complexity; omega)
  refine (div_le_div_of_nonneg_right hmajor hΓ.le).trans ?_
  convert he using 1
  ring

lemma critical_cut_partition_source_envelope {P : PsiTheory}
    (G : WeilPeterssonGeometry.{uu,vv} P) {H : HyperbolicCurveGeometry.{uu,vv,ww} G}
    (T : MulticurveTopology.{uu,vv,ww,zz} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      ∀ R : CutVertexPartition Q u v w,
      (∀ i, S.degree (R.oneVertex i)=1) → (∀ i, S.degree (R.twoVertex i)=2) →
      ∀ s : Finset (Orbits T S (g:=g) (n:=n)),
      (∀ o ∈ s, PartitionAdmissible S R (boundedAllocation T S o)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(complexity g n : ℝ)^((u : ℝ)-w+1)*
          unstableDiskCuspSeries (n/complexity g n)^u*
          unstableAnnulusCuspSeries (n/complexity g n)^v) := by
  obtain ⟨C₁,hC₁,G₁,he⟩ := WP.V5.Stage1.CriticalRaw.critical_cut_raw_majorant_proved
    G T MI k Q hk hQ A L hA hL
  obtain ⟨C₂,hC₂,G₂,hr⟩ := canonical_partition_gamma_source_envelope k Q u v w hk hw A hA
  refine ⟨C₁*C₂,mul_pos hC₁ hC₂,max G₁ G₂,?_⟩
  intro g hg n hcritical S hS R h01 h02 s hs
  refine (he g (by omega) n hcritical S s (PartitionAdmissible S R) hs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hb := mul_le_mul_of_nonneg_left (hr g (by omega) n hcritical S hS R h01 h02) hC₁.le
  convert hb using 1 <;> ring

lemma critical_cut_all_partitions_source_envelope {P : PsiTheory}
    (G : WeilPeterssonGeometry.{uu,vv} P) {H : HyperbolicCurveGeometry.{uu,vv,ww} G}
    (T : MulticurveTopology.{uu,vv,ww,zz} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
      ∀ s : Finset (Orbits T S (g:=g) (n:=n)),
      (∀ o ∈ s, HasPartition S u v w (boundedAllocation T S o)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*(complexity g n : ℝ)^((u : ℝ)-w+1)*unstableDiskCuspSeries (n/complexity g n)^u*unstableAnnulusCuspSeries (n/complexity g n)^v) := by
  classical
  obtain ⟨C,hC,G₀,hr⟩ := critical_cut_partition_source_envelope G T MI k Q u v w hk hQ hw A L hA hL
  let d : ℝ := Fintype.card (CutVertexPartition Q u v w)+1
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d*C,mul_pos hd hC,G₀,?_⟩
  intro g hg n hcritical S hS s hs
  let f : Orbits T S (g:=g) (n:=n) → ℝ≥0∞ := fun o =>
    ∫⁻ X, T.orbitSum o.val (cutLengthTest k L) X ∂wpProbability G g n
  have hc := cut_partition_sum_cover_bound s
    (fun R o => FitsPartition S R (boundedAllocation T S o)) hs f
    (C*(complexity g n : ℝ)^((u : ℝ)-w+1)*unstableDiskCuspSeries (n/complexity g n)^u*unstableAnnulusCuspSeries (n/complexity g n)^v) (by
      have hd : 0 ≤ unstableDiskCuspSeries ((n : ℝ)/complexity g n) :=
        by unfold unstableDiskCuspSeries; exact tsum_nonneg (fun q => by positivity)
      have ha : 0 ≤ unstableAnnulusCuspSeries ((n : ℝ)/complexity g n) :=
        by unfold unstableAnnulusCuspSeries; exact tsum_nonneg (fun q => by positivity)
      positivity)
  have hb : ∀ R : CutVertexPartition Q u v w,
      (∑ o ∈ s.filter (fun o => FitsPartition S R (boundedAllocation T S o)), f o) ≤
        ENNReal.ofReal (C*(complexity g n : ℝ)^((u : ℝ)-w+1)*unstableDiskCuspSeries (n/complexity g n)^u*unstableAnnulusCuspSeries (n/complexity g n)^v) := by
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

theorem critical_cut_source_envelope {P : PsiTheory}
  (G : WeilPeterssonGeometry.{aa,bb} P) {H : HyperbolicCurveGeometry.{aa,bb,cc} G}
  (T : MulticurveTopology.{aa,bb,cc,dd} G H) (MI : MirzakhaniIntegration G H T)
  (k Q u v w : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w)
  (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
  ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
    (n : ℝ) ≤ A*Real.sqrt g → ∀ S : CutSkeleton k Q, S.Connected →
    (∫⁻ X, cutPartitionCount T S (g:=g) (n:=n) u v w L X ∂wpProbability G g n) ≤
      ENNReal.ofReal (C*(complexity g n : ℝ)^((u : ℝ)-w+1)*unstableDiskCuspSeries (n/complexity g n)^u*unstableAnnulusCuspSeries (n/complexity g n)^v) := by
  classical
  obtain ⟨C,hC,G₀,hr⟩ := critical_cut_all_partitions_source_envelope G T MI k Q u v w hk hQ hw A L hA hL
  refine ⟨C,hC,G₀,?_⟩
  intro g hg n hcritical S hS
  unfold cutPartitionCount
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _ (cutLengthTest_measurable k L))]
  exact hr g hg n hcritical S hS _ (fun o ho =>
    actual_partition_canonical T S o ((mem_partitionOrbits T S u v w o).mp ho))

end WP.V5.Stage1.CriticalGraph
