import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.Integrable
import Papers.WP.Proof.Local.FixedGenusAHSecondMean.Contribution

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
namespace WP.V5.CuspSecondBound
open WP.V5.AHS2CurrentJoin WP.V5.FixedAHSecond
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedOrbit WP.V5.Stage1.SkeletonSeries
open WP.V5.AHJointAllocation WP.V5.OrbitalS2 WP.V5.Stage1.TwoRootLeading
open WP.V5.CompleteMean WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  (M:HuangBorderedModuliFamily.{u,v,w} G)

variable {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (N:NativeBorderedFamilySource Slices M)

/-- Exact positive NN/Bochner conversion with the SAME parent volume
and g^2. L1 is a proved analytic premise for this algebraic consumer. -/
theorem normalized_type_integral_eq_cusp {g n m k1 k2:ℕ}
    (p:SlotPattern (k1+k2)) (hp:(twoRootSkeleton p (Equiv.refl _)).Connected)
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (st0:Stable (t.1 0).val ((t.2 0).val+k1)) (st1:Stable (t.1 1).val ((t.2 1).val+k2))
    (cap0:2*(t.1 0).val+(t.2 0).val+k1≤ m+2) (cap1:2*(t.1 1).val+(t.2 1).val+k2≤ m+2)
    (hv:0<cuspVolume G g n) (hn:0<n) (f:ℝ→ℝ) (T:ℝ) (hfn:∀z,0≤f z)
    (mu:Measure (PositiveLengths (Fintype.card p.Edge)))
    (hi:Integrable (actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val st0 st1 f T g n) mu):
    ((∫⁻x,typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i) ∂mu)/
        ENNReal.ofReal (cuspVolume G g n))/ENNReal.ofReal ((n:ℝ)^2)=
      ENNReal.ofReal ((∫x,actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
        st0 st1 f T g n x ∂mu)/(n:ℝ)^2):=by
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
  exact (ENNReal.ofReal_div_of_pos (sq_pos_of_pos (by exact_mod_cast hn))).symm

end WP.V5.CuspSecondBound
