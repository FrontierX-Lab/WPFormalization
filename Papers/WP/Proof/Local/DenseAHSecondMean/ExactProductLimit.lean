import Papers.WP.Proof.Local.DenseAHSecondMean.Finite
import Papers.WP.Proof.Spectral.Huang.ActualPairS2.ExactLeadingProduct

/-! Equality of the original critical two-carrier limit and its first-moment product. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators _root_.Topology ENNReal
namespace WP.V5.DenseAHSecond
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.CompleteMean
open WP.V5.OrbitalS2 WP.V5.Local.SphereFamily
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
open WP.V5.Stage1.OrbitalEndpoint

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- At a positive density the original real planar limit is exactly the
product of its printed first moments for a nonnegative Huang test. -/
theorem planar_contribution_limit_eq_product (q0 q1 : ℕ × ℕ)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀ t, 0 ≤ f t) :
    planarLimitContribution M q0 q1 lam f T =
      typeContribution M q0 lam f T * typeContribution M q1 lam f T := by
  unfold planarLimitContribution typeContribution
  split_ifs with h0 h1
  · have hExact := (planar_profile_limit_ofReal M W0 Slices N _ _ _ _ h0.1 h1.1 h0.2 h1.2
      gs ns hg lam hlam hd f T B hf hpos).trans
      (actual_model_type_eq_printed_product M W0 Slices N _ _ _ _ h0.1 h1.1 h0.2 h1.2
        lam hlam f T B hf hpos)
    have hNon0 := actual_type_nonneg M _ _ h0.1 lam hlam f T hpos
    have hNon1 := actual_type_nonneg M _ _ h1.1 lam hlam f T hpos
    have hPlanar : 0 ≤ planarProfileLimit M q0.1 q0.2 q1.1 q1.2 h0.1 h1.1 lam f T := by
      unfold planarProfileLimit
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro p _
      apply integral_nonneg
      intro y
      have hav0 : 0 ≤ huangCarrierFibre G M 0 q0.1 q0.2 h0.1
          (firstSourceLengths p.val y).val f T := by
        rw [actual_average_raw_ratio]
        exact div_nonneg (actual_raw_nonneg M _ _ _ _ f T hpos) ENNReal.toReal_nonneg
      have hav1 : 0 ≤ huangCarrierFibre G M 0 q1.1 q1.2 h1.1
          (secondSourceLengths p.val y).val f T := by
        rw [actual_average_raw_ratio]
        exact div_nonneg (actual_raw_nonneg M _ _ _ _ f T hpos) ENNReal.toReal_nonneg
      exact mul_nonneg (mul_nonneg (mul_nonneg hav0 hav1)
        (Finset.prod_nonneg fun e _ => (y.property e).le))
        (actual_fixed_model_nonneg (G := G) p.val p.property _ _ _ _ h0.1 h1.1
          gs ns hg lam hlam hd y)
    rw [← ENNReal.ofReal_mul hNon0] at hExact
    simpa only [ENNReal.toReal_ofReal hPlanar, ENNReal.toReal_ofReal (mul_nonneg hNon0 hNon1)]
      using congrArg ENNReal.toReal hExact
  all_goals simp only [zero_mul,mul_zero]

include W0 Slices N in
/-- The original critical two-carrier contribution is the product of the
two original fixed-type critical means. -/
theorem critical_pair_contribution_eq_product (q0 q1 : ℕ × ℕ)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop atTop)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀ t, 0 ≤ f t) :
    criticalPairContribution M q0 q1 f T =
      criticalTypeContribution M q0 f T * criticalTypeContribution M q1 f T := by
  have hL := critical_pair_model_tendsto M W0 Slices N q0 q1 gs ns hg hd f T B hf
  have hr := Classical.intrinsic_fibre_source W0 Slices M N
  have hR := (typeContribution_div_tendsto M hr f T B hf q0).mul
    (typeContribution_div_tendsto M hr f T B hf q1)
  apply tendsto_nhds_unique hL
  apply hR.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  have h := planar_contribution_limit_eq_product M W0 Slices N q0 q1 (fun n => n)
    (fun n => Nat.floor (lam*(n:ℝ))) tendsto_id lam hlam
    (by simpa only [Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop)
    f T B hf hpos
  rw [h]
  ring

include W0 Slices N in
/-- Adding precisely the original eligible types gives the square of the
original critical nonsimple first moment. -/
theorem critical_finite_pair_eq_functional_square
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop atTop)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀ t, 0 ≤ f t) :
    (∑ q0 ∈ finiteTypeSet T, ∑ q1 ∈ finiteTypeSet T, criticalPairContribution M q0 q1 f T) =
      (criticalNonsimpleFunctional M f T)^2 := by
  simp_rw [critical_pair_contribution_eq_product M W0 Slices N _ _ gs ns hg hd f T B hf hpos]
  rw [criticalNonsimple_eq_finite M (Classical.intrinsic_fibre_source W0 Slices M N) f T B hf,
    pow_two, Finset.sum_mul_sum]

include W0 Slices N in
/-- The complete original finite allocation sum has exactly the product
limit. Every positive-genus selected carrier in the original prefix is
included and tends to zero. -/
theorem actual_finite_dense_second_mean_eq_product (K : ℕ) (hK : 0 < K)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop atTop)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀ t, 0 ≤ f t) :
    Tendsto (fun m => ∑ q0 ∈ finiteTypeSet T, ∑ q1 ∈ finiteTypeSet T,
      ∑ z0 : Fin K, ∑ z1 : Fin K,
        genusNMeanContribution M q0 q1 z0.val z1.val f T (gs m) (ns m))
      atTop (𝓝 ((criticalNonsimpleFunctional M f T)^2)) := by
  let z : Fin K := ⟨0,hK⟩
  have hz (v : Fin K) : v.val = 0 ↔ v = z := by
    constructor
    · intro h
      exact Fin.ext h
    · rintro rfl
      rfl
  have hGenus (L : ℝ) :
      (∑ z0 : Fin K, ∑ z1 : Fin K, if z0.val=0 ∧ z1.val=0 then L else 0) = L := by
    simp_rw [hz,ite_and]
    simp
  have hSum := tendsto_finsetSum (finiteTypeSet T) (fun q0 _ =>
    tendsto_finsetSum (finiteTypeSet T) (fun q1 _ =>
      tendsto_finsetSum Finset.univ (fun z0 _ => tendsto_finsetSum Finset.univ (fun z1 _ =>
        genus_n_contribution_tendsto M W0 Slices N q0 q1 (z0 : Fin K).val (z1 : Fin K).val
          gs ns hg hd f T B hf))))
  simp_rw [hGenus] at hSum
  rwa [critical_finite_pair_eq_functional_square M W0 Slices N gs ns hg hd f T B hf hpos] at hSum

end WP.V5.DenseAHSecond
