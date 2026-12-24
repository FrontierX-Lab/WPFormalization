import Papers.WP.Proof.Local.NonsimpleFiniteMean.Model
import Papers.WP.Proof.Local.ActualOrbitalRankless.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
namespace WP.V5.NonsimpleFirstMean
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalRankless
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.OrbitalTypeBudget
open WP.V5.SourceLabels WP.V5.Stage1.RootedGenus WP.V5.RootRegularity
open WP.V5.NonsimplePatternMean WP.V5.NonsimpleFiniteMean WP.V5.OrbitalPartition

/-- Positivity of the ORIGINAL nonsimple full-repetition statistic. -/
theorem original_nonsimple_nonnegative (B:BorderedGeometry.{u,v})(f:ℝ→ℝ)(T:ℝ)
    (hf:∀x,0≤f x):0≤nonsimpleOrbital B f T:=by
  unfold nonsimpleOrbital
  apply Finset.sum_nonneg
  intro gamma _hg
  apply Finset.sum_nonneg
  intro nu _hn
  have hl:0≤B.curves.length gamma:=(B.curves.representative gamma).period_pos.le
  exact div_nonneg (mul_nonneg hl (hf _)) (Real.sinh_nonneg_iff.mpr (by positivity))

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

/-- The original complete kernel is a sum of actual nonnegative volumes,
with ALL individually labelled cusps and all original exterior genera. -/
theorem pattern_kernel_nonnegative {n k:ℕ}(p:SlotPattern k)(g h a:ℕ)
    (y:PositiveLengths (Fintype.card p.Edge)):
    0≤jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val:=by
  rw [←root_cusp_volume_sum (G:=G) (n:=n) p g h a y]
  exact Finset.sum_nonneg (fun z _=>Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg))

include W0 Slices N in
/-- Positivity of the actual numerical density is derived from the OWN
complete-source root dictionary, even for zero-volume fibres. -/
theorem actual_density_nonnegative {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hNonneg:∀x,0≤f x)(g n:ℕ)
    (y:PositiveLengths (Fintype.card p.Edge)):
    0≤patternDensity M p h a st f T g n y:=by
  let V:=jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val
  let F:=huangCarrierFibre G M h a k st (sourceRootLengths p y).val f T
  have hprod:0≤F*V:=by
    dsimp only [F,V]
    rw [←root_cusp_volume_sum (G:=G) (n:=n) p g h a y,Finset.mul_sum]
    apply Finset.sum_nonneg
    intro z _hz
    rw [mul_comm,←allocated_root_source_weight W0 Slices M N p g h a z st y f T B hf]
    exact mul_nonneg (Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg))
      (rootAverage_nonnegative M _ _ _ y f T hNonneg)
  have hJ:0≤∏i,y.val i:=Finset.prod_nonneg (fun i _=>(y.property i).le)
  have he:patternDensity M p h a st f T g n y=(F*V)*(∏i,y.val i)/cuspVolume G g n:=by
    unfold patternDensity patternAverage F V
    ring
  rw [he]
  exact div_nonneg (mul_nonneg hprod hJ) ENNReal.toReal_nonneg

include W0 Slices N in
/-- The original total complexity cutoff, including its exact floor,
is a consequence of the actual intrinsic support bound. -/
theorem actual_density_zero_of_budget {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)
    (hout:¬2*h+a+k≤⌊2*T/Real.pi⌋₊+2)(g n:ℕ)
    (y:PositiveLengths (Fintype.card p.Edge)):
    patternDensity M p h a st f T g n y=0:=by
  have hm:⌊2*T/Real.pi⌋₊+1≤carrierComplexity h a k:=by unfold carrierComplexity;omega
  have hmr:(⌊2*T/Real.pi⌋₊:ℝ)+1≤(carrierComplexity h a k:ℝ):=by exact_mod_cast hm
  have hlarge:2*T/Real.pi<(carrierComplexity h a k:ℝ):=
    (Nat.lt_floor_add_one (2*T/Real.pi)).trans_le hmr
  obtain ⟨K,_hK,hreg⟩:=actual_pattern_regularity W0 Slices M N
  have hz:=((hreg p h a st f T B hf).2 y).2.2.2 hlarge
  simp only [patternDensity,hz,zero_mul]

/-- Actual WP normalization converts the exact NN kernel integrand to
the SAME numerical patternDensity, with ONE physical Jacobian. -/
theorem normalized_pattern_integrand {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (f:ℝ→ℝ)(T:ℝ)(g n:ℕ)(hV:0<cuspVolume G g n)
    (y:PositiveLengths (Fintype.card p.Edge)):
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
      (ENNReal.ofReal (huangCarrierFibre G M h a k st (sourceRootLengths p y).val f T)*
       ENNReal.ofReal (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val)*
       ∏i,ENNReal.ofReal (y.val i))=
    ENNReal.ofReal (patternDensity M p h a st f T g n y):=by
  let V:=jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val
  let F:=huangCarrierFibre G M h a k st (sourceRootLengths p y).val f T
  have hK:0≤V:=pattern_kernel_nonnegative (G:=G) (n:=n) p g h a y
  have hJ:0≤∏i,y.val i:=Finset.prod_nonneg (fun i _=>(y.property i).le)
  have he:patternDensity M p h a st f T g n y=(F*V)*(∏i,y.val i)/cuspVolume G g n:=by
    unfold patternDensity patternAverage F V
    ring
  rw [he,ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_mul' hJ,ENNReal.ofReal_mul' hK,
    ENNReal.ofReal_prod_of_nonneg (fun i _=>(y.property i).le)]
  dsimp only [F,V]
  rw [div_eq_mul_inv]
  ac_rfl

end WP.V5.NonsimpleFirstMean
