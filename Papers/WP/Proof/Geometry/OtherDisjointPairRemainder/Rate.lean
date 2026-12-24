import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Allocation
import Papers.WP.Proof.Coefficients.V5LeadingFixedDensity.Parameters
import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.CompactScalars

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe uu vv
namespace WP.V5.Stage1.OtherDisjointPairs
open Set Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.GraphCoefficient
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph

/-- The genuine full zero-boundary genus-sum coefficient is uniformly
bounded for EVERY subleading two-edge profile on the entire fixed compact
density interval. The actual physical kernel is subsequently bounded by
this coefficient using the proved exp(x0+x1) boundary majorant. -/
theorem subleading_coefficient_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    (u v w : ℕ) (p : Fin w→ℕ) (hp : ∀i,1≤p i)
    (hslots : (∑i,p i)+u+2*v=4) (hQ : u+v+w≤3) (hu : u≤w)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) :
    ∃K M : ℝ,0<K ∧ 0<M ∧ ∀g n : ℕ,
      graphGenusThreshold 0 4 0 u v w 2≤g →
      M≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → primitiveSaddleX g n∈Icc a b →
      PowerSeries.coeff n (classifiedGraphSeries P G (u+v) w (g-(3-(u+v+w)))
        (capDegrees u v) p (fun _ _ => 0) (fun _ _ => 0))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)≤K := by
  obtain ⟨C,M,hC,hM,hbound⟩ := classified_coefficient_fixed_profile P G 0 4 0 u v w 2 p
    (Or.inr rfl) hp (by simpa using hslots) (by omega) 0 le_rfl
  have hx (x : ℝ) (h : x∈Icc a b) : x∈Ico (0 : ℝ) xCritical :=
    ⟨(ha.le.trans h.1),(h.2.trans_lt hb)⟩
  have hY (x : ℝ) (h : x∈Icc a b) : inverseY x∈Ico (0 : ℝ) y₀ := (inverseY_branch x (hx x h)).1
  have hinv : ContinuousOn inverseY (Icc a b) := fun x h =>
    (Analysis.inverseY_analyticAt_interior x (hx x h)).continuousAt.continuousWithinAt
  have hz : ContinuousOn (fun x => Z (inverseY x)) (Icc a b) :=
    Analysis.Z_continuousOn_parameter.comp hinv hY
  have hrY : ContinuousOn r (Ico (0 : ℝ) y₀) :=
    continuousOn_iff_continuous_domRestrict.mpr Analysis.r_continuous_interior
  have hr : ContinuousOn (fun x => r (inverseY x)) (Icc a b) := hrY.comp hinv hY
  let F : ℝ→ℝ := fun x => x⁻¹*Z (inverseY x)^((1 : ℤ)-u)*
    Real.rpow (r (inverseY x)) ((3-(u : ℝ)-2*(v : ℝ))/2)
  have hF : ContinuousOn F (Icc a b) :=
    (((continuousOn_id.inv₀ (fun x h => (ha.trans_le h.1).ne')).mul
      (hz.zpow₀ _ (fun x h => Or.inl (Analysis.marked_Z_pos _ (hY x h)).ne'))).mul
        (hr.rpow_const (fun x h => Or.inl (r_pos _ (hY x h)).ne')))
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image hF
  let B : ℝ := max 1 D
  have hB : 0<B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C*B,M,mul_pos hC hB,hM,?_⟩
  intro g n hg hsize hparent
  have ht := hbound g n 0 hg (Nat.zero_le n) hsize (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => ⟨le_rfl,le_rfl⟩) (fun _ _ => ⟨le_rfl,le_rfl⟩)
  simp only [Nat.sub_zero,two_edge_deficit] at ht
  rw [two_edge_pattern] at ht
  have hg1 : 1≤g := by
    unfold graphGenusThreshold at hg
    have hh := (le_max_left _ _).trans hg
    omega
  have hxp : 0<primitiveSaddleX g n := ha.trans_le hparent.1
  have hfp : 0≤F (primitiveSaddleX g n) := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hxp.le)
      (zpow_nonneg (Analysis.marked_Z_pos _ (hY _ hparent)).le _))
        (Real.rpow_nonneg (r_pos _ (hY _ hparent)).le _)
  have hFB : F (primitiveSaddleX g n)≤B := (hD ⟨_,hparent,rfl⟩).trans (le_max_right _ _)
  calc
    _ ≤ (C*F (primitiveSaddleX g n))*(g : ℝ)^((u : ℤ)-w) := by
      convert ht.2 using 1
      simp only [Nat.cast_zero,zero_sub,zpow_neg_one,F]
      ring
    _ ≤ (C*F (primitiveSaddleX g n))*1 :=
      mul_le_mul_of_nonneg_left (subleading_genus_power u w g hu hg1) (mul_nonneg hC.le hfp)
    _ ≤ C*B := by rw [mul_one];exact mul_le_mul_of_nonneg_left hFB hC.le

/-- The COMPLETE actual same-G physical allocation sum for every fixed
subleading source profile is O(g), uniformly over the ENTIRE physical
length box. Positive-density source limits supply every size and compact
condition internally, preserving all initial finite exceptional indices. -/
theorem partition_volume_linear_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    {Q u v w : ℕ} (S : WP.Critical.CutSkeleton 2 Q)
    (R : WP.Critical.CutVertexPartition Q u v w) (hS : S.Connected)
    (h1 : ∀i,S.degree (R.oneVertex i)=1) (h2 : ∀i,S.degree (R.twoVertex i)=2)
    (hQ : Q≤3) (hu : u≤w) (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (_hL0 : 0≤L0) :
    ∃C : ℝ,0<C ∧ ∀ᶠj in atTop,∀x : Fin 2→ℝ,(∀i,x i∈Icc (0 : ℝ) L0) →
      partitionVolume S R P G (gs j) (ns j) x/cuspVolume G (gs j) (ns j)≤C*(gs j : ℝ) := by
  have hn := WP.V5.Stage1.LeadingLimit.cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a,b,ha,hb,hcompact⟩ := WP.V5.Stage1.LeadingLimit.actual_parent_eventual_compact gs ns hg lam hlam hd
  have hp (i) : 1 ≤ stableDegrees S R i := S.degree_pos (by norm_num) hS (R.stableVertex i)
  have hslots : (∑i,stableDegrees S R i)+u+2*v=4 := by
    have h := R.degrees_sum (fun i => S.degree i) h1 h2
    have hh := S.sum_degree
    change (∑i,S.degree (R.stableVertex i))+u+2*v=4
    omega
  have hQc : u+v+w≤3 := by rw [←R.components_eq];exact hQ
  obtain ⟨K,M,hK,hM,hbound⟩ := subleading_coefficient_bound P G u v w (stableDegrees S R) hp hslots hQc hu a b ha hb
  let C : ℝ := (lam+1)*(2*Real.pi^2)^(-(2 : ℤ))*Real.exp (2*L0)*K
  have hC : 0<C := by dsimp only [C];positivity
  have hgr : Tendsto (fun j => (gs j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hg
  have hnr : Tendsto (fun j => (ns j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hn
  have hratio := hd.eventually (eventually_lt_nhds (show lam<lam+1 by linarith))
  refine ⟨C,hC,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1,
    hg.eventually_ge_atTop (graphGenusThreshold 0 4 0 u v w 2),
    hgr.eventually_ge_atTop (M+1),hnr.eventually_ge_atTop (M+1),hcompact,hratio] with j hgj hnj hgT hgM hnM hxc hr
  intro x hx
  have hsize : M≤ min (2*(gs j : ℝ)-1) ((ns j-1 : ℕ) : ℝ) := by
    refine le_min (by linarith) ?_
    rw [Nat.cast_sub hnj,Nat.cast_one]
    linarith
  have hc := hbound (gs j) (ns j) hgT hsize hxc
  rw [←R.components_eq] at hc
  have hgp : 0<(gs j : ℝ) := by exact_mod_cast (show 0<gs j by omega)
  have hnc : (ns j : ℝ)≤(lam+1)*(gs j : ℝ) := (div_le_iff₀ hgp).mp hr.le
  have he : Real.exp (x 0+x 1)≤Real.exp (2*L0) := Real.exp_le_exp.mpr (by linarith [(hx 0).2,(hx 1).2])
  calc
    _ ≤ ((ns j : ℝ)*(2*Real.pi^2)^(-(2 : ℤ)))*Real.exp (x 0+x 1)*
        (PowerSeries.coeff (ns j) (classifiedGraphSeries P G (u+v) w ((gs j)-(3-Q))
          (capDegrees u v) (stableDegrees S R) (fun _ _ => 0) (fun _ _ => 0))/
            realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)) :=
      partition_volume_majorant S R P G hS h1 h2 (gs j) (ns j) hgj hQ hnj x (fun i => (hx i).1)
    _ ≤ ((ns j : ℝ)*(2*Real.pi^2)^(-(2 : ℤ)))*Real.exp (x 0+x 1)*K :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ (((lam+1)*(gs j : ℝ))*(2*Real.pi^2)^(-(2 : ℤ)))*Real.exp (2*L0)*K := by
      gcongr
    _ = C*(gs j : ℝ) := by dsimp only [C];ring

end WP.V5.Stage1.OtherDisjointPairs
