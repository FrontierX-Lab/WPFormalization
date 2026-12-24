import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.Density

/-! Genuine L1 and positive NN/Bochner normalization for the SAME actual
two-root density. These are analytic consumers of actual intrinsic bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.AHS2CurrentJoin
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedOrbit WP.V5.Stage1.SkeletonSeries
open WP.V5.AHJointAllocation WP.V5.OrbitalS2 WP.V5.Stage1.TwoRootLeading
open WP.V5.CompleteMean WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  (M:HuangBorderedModuliFamily.{u,v,w} G)

theorem density_nonnegative {k1 k2:ℕ} (p:SlotPattern (k1+k2))
    (z0 z1 a0 a1:ℕ) (st0:Stable z0 (a0+k1)) (st1:Stable z1 (a1+k2))
    (f:ℝ→ℝ) (T:ℝ) (hfn:∀t,0≤f t) (g n:ℕ)
    (x:PositiveLengths (Fintype.card p.Edge)):
    0≤actualDensity M p z0 z1 a0 a1 st0 st1 f T g n x:=by
  have hK:0≤jointKernel P G (twoRootSkeleton p (Equiv.refl _)) (roots p)
      (rootProfile p z0 z1) (rootProfile p a0 a1) g n x.val:=by
    rw [←assignments_sum]
    exact Finset.sum_nonneg (fun a _=>assignmentWeight_nonneg _ _ _ _ _ _ _)
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (actual_average_nonnegative M _ _ _ st0 (firstSourceLengths p x).val f T hfn)
    (actual_average_nonnegative M _ _ _ st1 (secondSourceLengths p x).val f T hfn))
    (Finset.prod_nonneg (fun i _=>(x.property i).le)))
    (div_nonneg hK ENNReal.toReal_nonneg)

variable {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- True undivided physical density L1 for ANY parent n>0, not just
eventually on a chosen sequence. Signed Huang tests are retained. -/
theorem full_density_integrable {k1 k2:ℕ} (p:SlotPattern (k1+k2))
    (z0 z1 a0 a1:ℕ) (st0:Stable z0 (a0+k1)) (st1:Stable z1 (a1+k2))
    (hk0:1≤k1) (hk1:1≤k2) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B)
    (g n:ℕ) (hn:0<n):
    Integrable (actualDensity M p z0 z1 a0 a1 st0 st1 f T g n) positiveLengthMeasure:=by
  have hT:0≤T:=hf.1
  have hW:0≤2*T:=by positivity
  let Q:=fun x:PositiveLengths (Fintype.card p.Edge)=>
    (jointKernel P G (twoRootSkeleton p (Equiv.refl _)) (roots p)
      (rootProfile p z0 z1) (rootProfile p a0 a1) g n x.val/cuspVolume G g n)/(n:ℝ)
  have hm:Measurable Q:=((measurable_jointKernel (twoRootSkeleton p (Equiv.refl _)) (roots p)
    (rootProfile p z0 z1) (rootProfile p a0 a1) g n).div_const _).div_const _
  obtain ⟨C,hC,hBC⟩:=bounded_jointKernel_on_box (G:=G) (twoRootSkeleton p (Equiv.refl _))
    (roots p) (rootProfile p z0 z1) (rootProfile p a0 a1) g n (2*T)
  obtain ⟨_D,_hD,hBound⟩:=actual_weighted_integral_bound M p W0 Slices N
    z0 z1 a0 a1 st0 st1 hk0 hk1 T B (2*T) hW
  have hi:Integrable (fun x:PositiveLengths (Fintype.card p.Edge)=>
      actualRootWeight M p z0 z1 a0 a1 st0 st1 f T x*(∏i,x.val i)*Q x)
      (positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))):=
    (hBound f hf C Q hC hm hBC).1
  have hne:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have heq:actualDensity M p z0 z1 a0 a1 st0 st1 f T g n=
      (fun x:PositiveLengths (Fintype.card p.Edge)=>
        (actualRootWeight M p z0 z1 a0 a1 st0 st1 f T x*(∏i,x.val i)*Q x)*(n:ℝ)):=by
    funext x
    have hc:Q x*(n:ℝ)=jointKernel P G (twoRootSkeleton p (Equiv.refl _)) (roots p)
        (rootProfile p z0 z1) (rootProfile p a0 a1) g n x.val/cuspVolume G g n:=
      div_mul_cancel₀ _ hne
    calc
      _=(actualRootWeight M p z0 z1 a0 a1 st0 st1 f T x*(∏i,x.val i))*(Q x*(n:ℝ)):=by
        rw [hc]
        rfl
      _=_:=by ring
  have hBox:Integrable (actualDensity M p z0 z1 a0 a1 st0 st1 f T g n)
      (positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T))):=by
    rw [heq]
    exact hi.mul_const (n:ℝ)
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s:=physicalBox (Fintype.card p.Edge) (2*T)) hBox
  intro x hx
  rw [actualDensity,actual_weight_zero_off_box M p W0 Slices N z0 z1 a0 a1 st0 st1 hk0 hk1
    f T B hf x hx,zero_mul,zero_mul]

/-- Exact positive NN/Bochner conversion with the SAME parent volume
and g^2. L1 is a proved analytic premise for this algebraic consumer. -/
theorem normalized_type_integral_eq {g n m k1 k2:ℕ}
    (p:SlotPattern (k1+k2)) (hp:(twoRootSkeleton p (Equiv.refl _)).Connected)
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (st0:Stable (t.1 0).val ((t.2 0).val+k1)) (st1:Stable (t.1 1).val ((t.2 1).val+k2))
    (cap0:2*(t.1 0).val+(t.2 0).val+k1≤ m+2) (cap1:2*(t.1 1).val+(t.2 1).val+k2≤ m+2)
    (hv:0<cuspVolume G g n) (hg:0<g) (f:ℝ→ℝ) (T:ℝ) (hfn:∀z,0≤f z)
    (mu:Measure (PositiveLengths (Fintype.card p.Edge)))
    (hi:Integrable (actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val st0 st1 f T g n) mu):
    ((∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i) ∂mu)/
        ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((g:ℝ)^2)=
      ENNReal.ofReal ((∫x,actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
        st0 st1 f T g n x ∂mu)/(g:ℝ)^2):=by
  let D:=actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val st0 st1 f T g n
  have hNN:(∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i) ∂mu)=
      ENNReal.ofReal ((∫x,D x ∂mu)*cuspVolume G g n):=by
    calc
      _=∫⁻x,ENNReal.ofReal (D x*cuspVolume G g n) ∂mu:=by
        apply lintegral_congr
        intro x
        exact type_kernel_jacobian_eq_density M p hp t st0 st1 cap0 cap1 hv f T hfn x
      _=ENNReal.ofReal (∫x,D x*cuspVolume G g n ∂mu):=
        (ofReal_integral_eq_lintegral_ofReal (hi.mul_const _)
          (Filter.Eventually.of_forall (fun x=>mul_nonneg
            (density_nonnegative M p _ _ _ _ st0 st1 f T hfn g n x) hv.le))).symm
      _=_:=by rw [integral_mul_const]
  rw [hNN,ENNReal.ofReal_mul' hv.le,ENNReal.mul_div_cancel_right (by positivity) ENNReal.ofReal_ne_top]
  exact (ENNReal.ofReal_div_of_pos (sq_pos_of_pos (by exact_mod_cast hg))).symm

end WP.V5.AHS2CurrentJoin
