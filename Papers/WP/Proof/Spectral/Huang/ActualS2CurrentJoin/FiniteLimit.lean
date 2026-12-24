import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.Integrable

/-! The actual S2 kernel limit for an ARBITRARY fixed finite type box.
The full nonnegative Omega series bounds every finite prefix; no identity
between the physical source cap and the old printed prefix is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.AHS2CurrentJoin
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.NonsimpleFunctional
open WP.V5.OrbitalS2 WP.V5.OrbitalLeadingPair WP.V5.Stage1.TwoRootLeading
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  (M:HuangBorderedModuliFamily.{u,v,w} G)
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Any finite selected-type prefix is bounded by the actual full Omega
for a nonnegative test. The original infinite series is genuinely summable. -/
theorem finite_type_prefix_le_omega (Q:Finset (ℕ×ℕ)) (lam:ℝ) (hlam:0<lam)
    (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀t,0≤f t):
    0≤(∑q∈Q,typeContribution M q lam f T) ∧
      (∑q∈Q,typeContribution M q lam f T)≤nonsimpleFunctional M lam f T:=by
  have hn(q:ℕ×ℕ):0≤typeContribution M q lam f T:=
    actual_typeContribution_nonneg M q lam hlam f T hfn
  have hs:=nonsimpleFunctional_hasSum M
    (WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 Slices M N) f T B hf lam
  exact ⟨Finset.sum_nonneg (fun q _=>hn q),by
    change (∑q∈Q,typeContribution M q lam f T)≤∑'q,typeContribution M q lam f T
    exact hs.summable.sum_le_tsum Q (fun q _=>hn q)⟩

include W0 Slices N in
/-- ALL connected joint patterns, ALL original outside allocations and
ANY fixed finite inherited-type/genus ranges have an actual limit bounded
by SAME Omega_ns^2. This is a true generalization of the fixed printed
prefix, using the existing per-type limit and nonnegative summable series. -/
theorem actual_finite_box_mean_with_upper (Q:Finset (ℕ×ℕ)) (K:ℕ) (hK:0<K)
    (gs ns:ℕ→ℕ) (hg:Tendsto gs atTop atTop) (lam:ℝ) (hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀t,0≤f t):
    ∃L:ℝ,
      Tendsto (fun m=>∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
        genusMeanContribution M q0 q1 z0.val z1.val f T (gs m) (ns m)) atTop (𝓝 L) ∧
      L≤(nonsimpleFunctional M lam f T)^2:=by
  let z:Fin K:=⟨0,hK⟩
  have hz(v:Fin K):v.val=0↔v=z:=by
    constructor
    · intro h
      exact Fin.ext h
    · intro h
      rw [h]
  have hcollapse(A:ℝ):
      (∑z0:Fin K,∑z1:Fin K,if z0.val=0 ∧ z1.val=0 then A else 0)=A:=by
    simp_rw [hz,ite_and]
    simp
  let L:=∑q0∈Q,∑q1∈Q,planarLimitContribution M q0 q1 lam f T
  refine ⟨L,?_,?_⟩
  · have ht:=tendsto_finsetSum Q (fun q0 _=>tendsto_finsetSum Q (fun q1 _=>
      tendsto_finsetSum Finset.univ (fun z0 _=>tendsto_finsetSum Finset.univ (fun z1 _=>
        genus_contribution_mean_tendsto M W0 Slices N q0 q1 (z0:Fin K).val (z1:Fin K).val
          gs ns hg lam hlam hd f T B hf))))
    simp_rw [hcollapse] at ht
    exact ht
  · have hp:=finite_type_prefix_le_omega M W0 Slices N Q lam hlam f T B hf hfn
    calc
      _≤∑q0∈Q,∑q1∈Q,typeContribution M q0 lam f T*typeContribution M q1 lam f T:=by
        apply Finset.sum_le_sum
        intro q0 _hq0
        apply Finset.sum_le_sum
        intro q1 _hq1
        exact planar_contribution_limit_le M W0 Slices N q0 q1 gs ns hg lam hlam hd f T B hf hfn
      _=(∑q∈Q,typeContribution M q lam f T)^2:=by rw [pow_two,Finset.sum_mul_sum]
      _≤_:=by
        have hprod:0≤(nonsimpleFunctional M lam f T-(∑q∈Q,typeContribution M q lam f T))*
            (nonsimpleFunctional M lam f T+(∑q∈Q,typeContribution M q lam f T)):=
          mul_nonneg (sub_nonneg.mpr hp.2) (add_nonneg (hp.1.trans hp.2) hp.1)
        nlinarith

end WP.V5.AHS2CurrentJoin
