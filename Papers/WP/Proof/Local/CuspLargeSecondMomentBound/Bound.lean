import Papers.WP.Proof.Local.CuspLargeSecondMomentBound.Profile
import Papers.WP.Proof.Local.CuspLargePairCut.Source
import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.Indices

/-! Actual ambient second-moment comparison with the same finite numerical
S2 sum. The physical edge rank and both slot factorials are exact. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CuspSecondBound
open WP.V5.AHS2CurrentJoin WP.V5.FixedAHSecond
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.AHJointAllocation
open WP.V5.OrbitalS2 WP.V5.Stage1.TwoRootLeading
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  (M:HuangBorderedModuliFamily.{u,v,w} G)
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (N:NativeBorderedFamilySource Slices M)

theorem genus_mean_nonnegative_cusp (q0 q1:ℕ×ℕ) (z0 z1 g n:ℕ)
    (f:ℝ→ℝ) (T:ℝ) (hfn:∀t,0≤f t):
    0≤genusCuspMeanContribution M q0 q1 z0 z1 f T g n:=by
  unfold genusCuspMeanContribution
  split_ifs with h0 h1
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro p _hp
    exact div_nonneg (integral_nonneg (density_nonnegative M p.val _ _ _ _ h0.1 h1.1 f T hfn g n))
      (sq_nonneg _)
  · exact le_rfl
  · exact le_rfl

/-- Exact conversion of the finite numerical sum; positivity is proved
from the actual nonnegative AH density, including unstable zero terms. -/
theorem finite_box_ofReal_cusp (Q:Finset (ℕ×ℕ)) (K g n:ℕ)
    (f:ℝ→ℝ) (T:ℝ) (hfn:∀t,0≤f t):
    (∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
      ENNReal.ofReal (genusCuspMeanContribution M q0 q1 z0.val z1.val f T g n))=
    ENNReal.ofReal (∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
      genusCuspMeanContribution M q0 q1 z0.val z1.val f T g n):=by
  symm
  rw [ENNReal.ofReal_sum_of_nonneg (fun q0 _=>Finset.sum_nonneg (fun q1 _=>
    Finset.sum_nonneg (fun z0 _=>Finset.sum_nonneg (fun z1 _=>
      genus_mean_nonnegative_cusp M q0 q1 z0.val z1.val g n f T hfn))))]
  apply Finset.sum_congr rfl
  intro q0 _hq0
  rw [ENNReal.ofReal_sum_of_nonneg (fun q1 _=>Finset.sum_nonneg (fun z0 _=>
    Finset.sum_nonneg (fun z1 _=>genus_mean_nonnegative_cusp M q0 q1 z0.val z1.val g n f T hfn)))]
  apply Finset.sum_congr rfl
  intro q1 _hq1
  rw [ENNReal.ofReal_sum_of_nonneg (fun z0 _=>Finset.sum_nonneg (fun z1 _=>
    genus_mean_nonnegative_cusp M q0 q1 z0.val z1.val g n f T hfn))]
  apply Finset.sum_congr rfl
  intro z0 _hz0
  exact ENNReal.ofReal_sum_of_nonneg (fun z1 _=>
    genus_mean_nonnegative_cusp M q0 q1 z0.val z1.val g n f T hfn)

include W0 Slices N in
/-- The complete actual finite-type length expression is bounded by the
same numerical six-coordinate sum, preserving every variable weight. -/
theorem normalized_finite_type_sum_le_cusp {g n m:ℕ}
    (hv:0<cuspVolume G g n) (hn:0<n)
    (W:ℝ) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀t,0≤f t):
    ((∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
            ∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
        else 0)/ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((n:ℝ)^2)≤
      ENNReal.ofReal (∑q0∈(Finset.range (m+3)).product (Finset.range (m+3)),
        ∑q1∈(Finset.range (m+3)).product (Finset.range (m+3)),
        ∑z0:Fin (m+3),∑z1:Fin (m+3),
          genusCuspMeanContribution M q0 q1 z0.val z1.val f T g n):=by
  have hcomm(k1 k2:ℕ):
      (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
        ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
          ∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
        else 0)=
      ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
        ∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
        else 0:=by
    calc
      _=∑p:SlotPattern (k1+k2),∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
          if (twoRootSkeleton p (Equiv.refl _)).Connected then
            ∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
          else 0:=by
        apply Finset.sum_congr rfl
        intro p _hp
        split_ifs <;> simp only [Finset.sum_const_zero]
      _=_:=Finset.sum_comm
  rw [←finite_box_ofReal_cusp M _ _ g n f T hfn]
  rw [←six_root_coordinates_sum (m+3) (fun k0 k1 z0 z1 a0 a1=>
    ENNReal.ofReal (genusCuspMeanContribution M (a0,k0) (a1,k1) z0 z1 f T g n))]
  simp_rw [hcomm]
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k1 _hk1
  apply Finset.sum_le_sum
  intro k2 _hk2
  apply Finset.sum_le_sum
  intro t _ht
  simpa only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul] using
    profile_mean_le_cusp M W0 Slices N (k1:=k1) (k2:=k2) t hv hn W f T B hf hfn

include W0 Slices N in
/-- ORIGINAL ambient normalized second moment. The only remainder is
the literal original intersecting-pair statistic. The complete connected
S2 sum uses the SAME actual M and both physical slot factorials. -/
theorem original_nonsimple_second_moment_upper_cusp
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hn:3≤n)
    (T:ℝ) (hCusp:2*(WP.V5.Stage1.JointTopology.eulerCap (4*T)+2)<n)
    (f:ℝ→ℝ) (B:ℝ) (hf:HuangTest f T B) (hfn:∀t,0≤f t):
    (∫⁻X,ENNReal.ofReal ((WP.V5.OrbitalPartition.nonsimpleOrbital (A.model g n X) f T)^2)
      ∂wpProbability G g n)/ENNReal.ofReal ((n:ℝ)^2)≤
      ENNReal.ofReal (∑q0∈(Finset.range (WP.V5.Stage1.JointTopology.eulerCap (4*T)+3)).product
          (Finset.range (WP.V5.Stage1.JointTopology.eulerCap (4*T)+3)),
        ∑q1∈(Finset.range (WP.V5.Stage1.JointTopology.eulerCap (4*T)+3)).product
          (Finset.range (WP.V5.Stage1.JointTopology.eulerCap (4*T)+3)),
        ∑z0:Fin (WP.V5.Stage1.JointTopology.eulerCap (4*T)+3),
        ∑z1:Fin (WP.V5.Stage1.JointTopology.eulerCap (4*T)+3),
          genusCuspMeanContribution M q0 q1 z0.val z1.val f T g n)+
        (∫⁻X,ENNReal.ofReal |WP.V5.NSSecond.intersectingPairSum (A.model g n X) f f T|
          ∂wpProbability G g n)/ENNReal.ofReal ((n:ℝ)^2):=by
  have hst:Stable g n:=by unfold Stable;omega
  have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hst (by omega)
  have hm:G.wpMeasure g n (fun _=>0) univ=ENNReal.ofReal (cuspVolume G g n):=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hst (by simp))).symm
  have hProb(F:G.Moduli g n (fun _=>0)→ℝ≥0∞):
      (∫⁻X,F X ∂wpProbability G g n)=
        (∫⁻X,F X ∂G.wpMeasure g n (fun _=>0))/ENNReal.ofReal (cuspVolume G g n):=by
    rw [wpProbability,lintegral_smul_measure,hm,div_eq_mul_inv]
    exact mul_comm _ _
  rw [hProb,hProb]
  have hs:=WP.V5.CuspPairCut.original_nonsimple_wp_product_cusp_large W0 Slices M N Top (g:=g) (n:=n)
    T hCusp f f B B hf hf hfn hfn
  simp only [←pow_two] at hs
  have hs0:=mul_le_mul' hs (le_rfl:
    (ENNReal.ofReal (cuspVolume G g n))⁻¹≤(ENNReal.ofReal (cuspVolume G g n))⁻¹)
  have hs':=mul_le_mul' hs0 (le_rfl:
    (ENNReal.ofReal ((n:ℝ)^2))⁻¹≤(ENNReal.ofReal ((n:ℝ)^2))⁻¹)
  simp only [add_mul] at hs'
  have hnumerical:=normalized_finite_type_sum_le_cusp M W0 Slices N
    (m:=WP.V5.Stage1.JointTopology.eulerCap (4*T)) hv (by omega) (2*T) f T B hf hfn
  simp only [div_eq_mul_inv] at hnumerical ⊢
  exact hs'.trans (add_le_add hnumerical le_rfl)

end WP.V5.CuspSecondBound
