import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.FiniteLimit

/-! A physical source root profile is bounded by the SAME numerical
genusMeanContribution, with exact slot factorials and parent normalization.
No source moment is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.AHS2CurrentJoin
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

include W0 Slices N in
theorem normalized_pattern_integral_le {g n m k1 k2:ℕ}
    (p:SlotPattern (k1+k2)) (hp:(twoRootSkeleton p (Equiv.refl _)).Connected)
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (st0:Stable (t.1 0).val ((t.2 0).val+k1)) (st1:Stable (t.1 1).val ((t.2 1).val+k2))
    (cap0:2*(t.1 0).val+(t.2 0).val+k1≤ m+2) (cap1:2*(t.1 1).val+(t.2 1).val+k2≤ m+2)
    (hk0:1≤k1) (hk1:1≤k2) (hv:0<cuspVolume G g n) (hg:0<g) (hn:0<n)
    (W:ℝ) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀z,0≤f z):
    ((∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W))/
        ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((g:ℝ)^2)≤
      ENNReal.ofReal ((∫x,actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
        st0 st1 f T g n x ∂positiveLengthMeasure)/(g:ℝ)^2):=by
  calc
    _≤((∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure)/ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((g:ℝ)^2):=by
      gcongr
      exact Measure.restrict_le_self
    _=_:=normalized_type_integral_eq M p hp t st0 st1 cap0 cap1 hv hg f T hfn _
      (full_density_integrable M W0 Slices N p _ _ _ _ st0 st1 hk0 hk1 f T B hf g n hn)

/-- NN normalization distributes through a finite sum without any
nonzero/finite assumptions. Positivity is used later for real conversion. -/
theorem normalize_finite_sum {α:Type*} [Fintype α]
    (c v g:ℝ≥0∞) (f:α→ℝ≥0∞):
    (c*(∑a,f a))/v/g=c*(∑a,(f a)/v/g):=by
  simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,mul_assoc]

include W0 Slices N in
/-- Valid actual root profiles are bounded by exactly the numerical
coefficient used in the proved finite S2 limit. No extra two or volume
factor appears when the complete connected pattern set is summed. -/
theorem valid_profile_mean_le {g n m k1 k2:ℕ}
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (st0:Stable (t.1 0).val ((t.2 0).val+k1)) (st1:Stable (t.1 1).val ((t.2 1).val+k2))
    (cap0:2*(t.1 0).val+(t.2 0).val+k1≤ m+2) (cap1:2*(t.1 1).val+(t.2 1).val+k2≤ m+2)
    (hk0:1≤k1) (hk1:1≤k2) (hv:0<cuspVolume G g n) (hg:0<g) (hn:0<n)
    (W:ℝ) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀z,0≤f z):
    ((((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
        (∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)) else 0))/
        ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((g:ℝ)^2)≤
      ENNReal.ofReal (genusMeanContribution M ((t.2 0).val,k1) ((t.2 1).val,k2)
        (t.1 0).val (t.1 1).val f T g n):=by
  have hfac:((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹=
      ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹):=by
    rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_mul (by positivity)]
    simp
  have hnum(p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected}):
      0≤(∫x,actualDensity M p.val (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
        st0 st1 f T g n x ∂positiveLengthMeasure)/(g:ℝ)^2:=
    div_nonneg (integral_nonneg (density_nonnegative M p.val _ _ _ _ st0 st1 f T hfn g n)) (sq_nonneg _)
  have hsum:
      (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
        ENNReal.ofReal ((∫x,actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
          st0 st1 f T g n x ∂positiveLengthMeasure)/(g:ℝ)^2) else 0)=
      ∑p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
        ENNReal.ofReal ((∫x,actualDensity M p.val (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
          st0 st1 f T g n x ∂positiveLengthMeasure)/(g:ℝ)^2):=by
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (fun p=>by simp) _
  calc
    _≤((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ENNReal.ofReal ((∫x,actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
            st0 st1 f T g n x ∂positiveLengthMeasure)/(g:ℝ)^2) else 0):=by
      rw [normalize_finite_sum]
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro p _hp
      by_cases hp:(twoRootSkeleton p (Equiv.refl _)).Connected
      · rw [ite_eq_left hp,ite_eq_left hp]
        exact normalized_pattern_integral_le M W0 Slices N p hp t st0 st1 cap0 cap1 hk0 hk1
          hv hg hn W f T B hf hfn
      · simp only [ite_eq_right hp, ENNReal.zero_div, le_refl]
    _=_:=by
      rw [hsum,hfac,←ENNReal.ofReal_sum_of_nonneg (fun p _=>hnum p),
        ←ENNReal.ofReal_mul (by positivity)]
      unfold genusMeanContribution
      rw [dite_eq_left (show Stable (t.1 0).val ((t.2 0).val+k1) ∧1≤k1 from ⟨st0,hk0⟩),
        dite_eq_left (show Stable (t.1 1).val ((t.2 1).val+k2) ∧1≤k2 from ⟨st1,hk1⟩)]

include W0 Slices N in
/-- Invalid stable/complexity guards vanish in the actual source term;
zero slot orders have no connected two-root pattern. Thus no restriction
is added to the numerical finite type sum. -/
theorem profile_mean_le {g n m k1 k2:ℕ}
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (hv:0<cuspVolume G g n) (hg:0<g) (hn:0<n)
    (W:ℝ) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀z,0≤f z):
    ((((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
        (∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)) else 0))/
        ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((g:ℝ)^2)≤
      ENNReal.ofReal (genusMeanContribution M ((t.2 0).val,k1) ((t.2 1).val,k2)
        (t.1 0).val (t.1 1).val f T g n):=by
  by_cases hk:1≤k1 ∧ 1≤k2
  · by_cases hs:Stable (t.1 0).val ((t.2 0).val+k1) ∧
        Stable (t.1 1).val ((t.2 1).val+k2) ∧
        2*(t.1 0).val+(t.2 0).val+k1≤ m+2 ∧
        2*(t.1 1).val+(t.2 1).val+k2≤ m+2
    · exact valid_profile_mean_le M W0 Slices N t hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
        hk.1 hk.2 hv hg hn W f T B hf hfn
    · have hz (p:SlotPattern (k1+k2)) (x:PositiveLengths (Fintype.card p.Edge)):
          typeKernel M g m (n:=n) p t x f f T T=0:=by
        have h10:selectedRoots p 1≠selectedRoots p 0:=fun hh=>
          (by decide:(1:Fin 2)≠0) ((selectedRoots_injective p) hh)
        unfold typeKernel
        dsimp only
        simpa only [ite_true,ite_eq_right h10] using (dite_eq_right hs)
      simp only [hz,zero_mul,lintegral_zero,ite_self,Finset.sum_const_zero,mul_zero,ENNReal.zero_div]
      exact zero_le
  · have hconn(p:SlotPattern (k1+k2)):¬(twoRootSkeleton p (Equiv.refl _)).Connected:=
      fun hp=>hk (connected_root_degrees_pos p hp)
    simp only [hconn,ite_false,Finset.sum_const_zero,mul_zero,ENNReal.zero_div]
    exact zero_le

end WP.V5.AHS2CurrentJoin
