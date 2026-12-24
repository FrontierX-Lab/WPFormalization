import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.SumBound

/-! Exact normalization of the finite original Huang allocation on its perimeter box. -/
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
/-- Valid original root profiles equal their normalized coefficients on
the actual perimeter support. No extra two or volume
factor appears when the complete connected pattern set is summed. -/
theorem valid_profile_mean_eq {g n m k1 k2:ℕ}
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (st0:Stable (t.1 0).val ((t.2 0).val+k1)) (st1:Stable (t.1 1).val ((t.2 1).val+k2))
    (cap0:2*(t.1 0).val+(t.2 0).val+k1≤ m+2) (cap1:2*(t.1 1).val+(t.2 1).val+k2≤ m+2)
    (hk0:1≤k1) (hk1:1≤k2) (hv:0<cuspVolume G g n) (hg:0<g) (hn:0<n)
    (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀z,0≤f z):
    ((((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
        (∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))) else 0))/
        ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((g:ℝ)^2)=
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
    _=((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ENNReal.ofReal ((∫x,actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
            st0 st1 f T g n x ∂positiveLengthMeasure)/(g:ℝ)^2) else 0):=by
      rw [normalize_finite_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _hp
      by_cases hp:(twoRootSkeleton p (Equiv.refl _)).Connected
      · rw [ite_eq_left hp,ite_eq_left hp]
        rw [normalized_type_integral_eq M p hp t st0 st1 cap0 cap1 hv hg f T hfn _
          (full_density_integrable M W0 Slices N p _ _ _ _ st0 st1 hk0 hk1 f T B hf g n hn).integrableOn,
          actual_density_box_eq_full M p W0 Slices N _ _ _ _ st0 st1 hk0 hk1 f T B hf g n]
      · simp only [ite_eq_right hp, ENNReal.zero_div]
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
theorem profile_mean_eq {g n m k1 k2:ℕ}
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (hv:0<cuspVolume G g n) (hg:0<g) (hn:0<n)
    (f:ℝ→ℝ) (T B:ℝ) (hCap:⌊2*T/Real.pi⌋₊ ≤ m) (hf:HuangTest f T B) (hfn:∀z,0≤f z):
    ((((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
        (∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))) else 0))/
        ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((g:ℝ)^2)=
      ENNReal.ofReal (genusMeanContribution M ((t.2 0).val,k1) ((t.2 1).val,k2)
        (t.1 0).val (t.1 1).val f T g n):=by
  by_cases hk:1≤k1 ∧ 1≤k2
  · by_cases hs:Stable (t.1 0).val ((t.2 0).val+k1) ∧
        Stable (t.1 1).val ((t.2 1).val+k2) ∧
        2*(t.1 0).val+(t.2 0).val+k1≤ m+2 ∧
        2*(t.1 1).val+(t.2 1).val+k2≤ m+2
    · exact valid_profile_mean_eq M W0 Slices N t hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
        hk.1 hk.2 hv hg hn f T B hf hfn
    · have hz (p:SlotPattern (k1+k2)) (x:PositiveLengths (Fintype.card p.Edge)):
          typeKernel M g m (n:=n) p t x f f T T=0:=by
        have h10:selectedRoots p 1≠selectedRoots p 0:=fun hh=>
          (by decide:(1:Fin 2)≠0) ((selectedRoots_injective p) hh)
        unfold typeKernel
        dsimp only
        simpa only [ite_true,ite_eq_right h10] using (dite_eq_right hs)
      simp only [hz,zero_mul,lintegral_zero,ite_self,Finset.sum_const_zero,mul_zero,ENNReal.zero_div]
      symm
      unfold genusMeanContribution
      split_ifs with h0 h1
      · have hHigh : ⌊2*T/Real.pi⌋₊+2<2*(t.1 0).val+(t.2 0).val+k1 ∨
            ⌊2*T/Real.pi⌋₊+2<2*(t.1 1).val+(t.2 1).val+k2 := by
          by_contra! h
          exact hs ⟨h0.1,h1.1,by omega,by omega⟩
        have hD (p : {p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected}) :
            actualDensity M p.val (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
              h0.1 h1.1 f T g n = 0 := by
          funext x
          rw [actualDensity,actual_weight_zero_excess_type M p.val W0 Slices N _ _ _ _
            h0.1 h1.1 hk.1 hk.2 f T B hf hHigh x,zero_mul,zero_mul,Pi.zero_apply]
        simp only [hD,Pi.zero_apply,integral_zero,zero_div,Finset.sum_const_zero,mul_zero,ENNReal.ofReal_zero]
      · exact ENNReal.ofReal_zero
      · exact ENNReal.ofReal_zero
  · have hconn(p:SlotPattern (k1+k2)):¬(twoRootSkeleton p (Equiv.refl _)).Connected:=
      fun hp=>hk (connected_root_degrees_pos p hp)
    simp only [hconn,ite_false,Finset.sum_const_zero,mul_zero,ENNReal.zero_div]
    symm
    unfold genusMeanContribution
    split_ifs with h0 h1
    · exact False.elim (hk ⟨h0.2,h1.2⟩)
    · exact ENNReal.ofReal_zero
    · exact ENNReal.ofReal_zero

include W0 Slices N in
/-- The complete actual finite-type length expression equals the
same numerical six-coordinate sum, preserving every variable weight. -/
theorem normalized_finite_type_sum_eq {g n m:ℕ}
    (hv:0<cuspVolume G g n) (hg:0<g) (hn:0<n)
    (f:ℝ→ℝ) (T B:ℝ) (hCap:⌊2*T/Real.pi⌋₊ ≤ m) (hf:HuangTest f T B) (hfn:∀t,0≤f t):
    ((∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
            ∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))
        else 0)/ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((g:ℝ)^2)=
      ENNReal.ofReal (∑q0∈(Finset.range (m+3)).product (Finset.range (m+3)),
        ∑q1∈(Finset.range (m+3)).product (Finset.range (m+3)),
        ∑z0:Fin (m+3),∑z1:Fin (m+3),
          genusMeanContribution M q0 q1 z0.val z1.val f T g n):=by
  have hcomm(k1 k2:ℕ):
      (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
        ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
          ∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))
        else 0)=
      ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
        ∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))
        else 0:=by
    calc
      _=∑p:SlotPattern (k1+k2),∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
          if (twoRootSkeleton p (Equiv.refl _)).Connected then
            ∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))
          else 0:=by
        apply Finset.sum_congr rfl
        intro p _hp
        split_ifs <;> simp only [Finset.sum_const_zero]
      _=_:=Finset.sum_comm
  rw [←finite_box_ofReal M _ _ g n f T hfn]
  rw [←six_root_coordinates_sum (m+3) (fun k0 k1 z0 z1 a0 a1=>
    ENNReal.ofReal (genusMeanContribution M (a0,k0) (a1,k1) z0 z1 f T g n))]
  simp_rw [hcomm]
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k1 _hk1
  apply Finset.sum_congr rfl
  intro k2 _hk2
  apply Finset.sum_congr rfl
  intro t _ht
  simpa only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul] using
    profile_mean_eq M W0 Slices N (k1:=k1) (k2:=k2) t hv hg hn f T B hCap hf hfn

end WP.V5.AHS2CurrentJoin
