import Papers.WP.Proof.Local.FixedGenusAHSecondMean.Mean
import Papers.WP.Proof.Local.DenseAHSecondMean.Finite
import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Aggregate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.FixedAHSecond
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.CompleteMean
open WP.V5.OrbitalS2 WP.V5.Local.SphereFamily WP.V5.DenseAHSecond
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
open WP.V5.Stage1.OrbitalEndpoint

/-- SAME literal actual full connected-pattern integral in n² scale.
The g=0 branch is retained rather than multiplied by a default g² inverse. -/
def genusCuspMeanContribution (q0 q1:ℕ×ℕ)(z0 z1:ℕ)(f:ℝ→ℝ)(T:ℝ)(g n:ℕ):ℝ:=
 if h0:Stable z0 (q0.1+q0.2)∧1≤q0.2 then
  if h1:Stable z1 (q1.1+q1.2)∧1≤q1.2 then
   (((q0.2.factorial:ℝ)*(q1.2.factorial:ℝ))⁻¹)*
   ∑p:{p:SlotPattern (q0.2+q1.2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
    (∫y,actualDensity M p.val z0 z1 q0.1 q1.1 h0.1 h1.1 f T g n y ∂positiveLengthMeasure)/(n:ℝ)^2
  else 0
 else 0

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- The critical integral comparison is independent of any ambient genus.
A genuine auxiliary dense sequence discharges the old proof-only parameters. -/
theorem critical_finite_pair_upper_unconditional (Q:Finset (ℕ×ℕ))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 (∑q0∈Q,∑q1∈Q,criticalPairContribution M q0 q1 f T)≤
  (criticalNonsimpleFunctional M f T)^2:=by
 have hd:Tendsto (fun n:ℕ=>((n^2:ℕ):ℝ)/(n:ℝ)) atTop atTop:=by
  apply tendsto_natCast_atTop_atTop.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hz:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
 exact WP.V5.DenseAHSecond.critical_finite_pair_upper M W0 Slices N Q
  (fun n=>n) (fun n=>n^2) tendsto_id hd f T B hf hpos

include W0 Slices N in
/-- The existing actual full-genus source contribution in n² scale has
its critical AH limit, including the exact positive-genus zero branch. -/
theorem genus_cusp_contribution_fixed_genus_tendsto (q0 q1:ℕ×ℕ)(z0 z1:ℕ)
 (g:ℕ)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>genusCuspMeanContribution M q0 q1 z0 z1 f T g m) atTop
  (𝓝 (if z0=0∧z1=0 then criticalPairContribution M q0 q1 f T else 0)):=by
 by_cases h0:Stable z0 (q0.1+q0.2)∧1≤q0.2
 · by_cases h1:Stable z1 (q1.1+q1.2)∧1≤q1.2
   · have ht:=(tendsto_finsetSum Finset.univ
      (fun(p:{p:SlotPattern (q0.2+q1.2)//(twoRootSkeleton p (Equiv.refl _)).Connected}) _=>
       actual_full_fixed_genus_second_mean_tendsto M p.val W0 Slices N p.property z0 z1 q0.1 q1.1
        h0.1 h1.1 h0.2 h1.2 g f T B hf)).const_mul
       (((q0.2.factorial:ℝ)*(q1.2.factorial:ℝ))⁻¹)
     have he:(((q0.2.factorial:ℝ)*(q1.2.factorial:ℝ))⁻¹)*
       (∑p:{p:SlotPattern (q0.2+q1.2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
        ∫y,actualRootWeight M p.val z0 z1 q0.1 q1.1 h0.1 h1.1 f T y*(∏e,y.val e)*
         criticalModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
          (rootProfile p.val z0 z1) (rootProfile p.val q0.1 q1.1) y.val
         ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)))=
       if z0=0∧z1=0 then criticalPairContribution M q0 q1 f T else 0:=by
      by_cases hz:z0=0∧z1=0
      · obtain ⟨rfl,rfl⟩:=hz
        simp only [and_self,ite_true,criticalPairContribution,dite_eq_left h0,dite_eq_left h1,criticalProfileLimit]
      · rw [ite_eq_right hz]
        have hn:z0≠0∨z1≠0:=by tauto
        refine mul_eq_zero_of_right _ ?_
        apply Finset.sum_eq_zero
        intro p _
        apply integral_eq_zero_of_ae
        exact Eventually.of_forall (fun y=>by
         dsimp only
         rw [two_root_critical_nonplanar_zero (G:=G) p.val p.property z0 z1 q0.1 q1.1 h0.1 h1.1 hn y,mul_zero]
         rfl)
     rw [he] at ht
     exact ht.congr' (Eventually.of_forall (fun m=>by
       dsimp only [genusCuspMeanContribution]
       simp only [dite_eq_left h0,dite_eq_left h1]))
   · have hz: (if z0=0∧z1=0 then criticalPairContribution M q0 q1 f T else 0)=0:=by
      split_ifs with hz
      · obtain ⟨rfl,rfl⟩:=hz
        simp only [criticalPairContribution,dite_eq_right h1,dite_eq_left h0]
      · rfl
     simp only [hz,genusCuspMeanContribution,dite_eq_left h0,dite_eq_right h1]
     exact tendsto_const_nhds
 · have hz: (if z0=0∧z1=0 then criticalPairContribution M q0 q1 f T else 0)=0:=by
    split_ifs with hz
    · obtain ⟨rfl,rfl⟩:=hz
      simp only [criticalPairContribution,dite_eq_right h0]
    · rfl
   simp only [hz,genusCuspMeanContribution,dite_eq_right h0]
   exact tendsto_const_nhds

include W0 Slices N in
/-- COMPLETE actual AH second-order numerical supplier in original n²
normalization. Every finite type/genus box and all connected source
patterns remain; the limiting upper constant is SAME critical Ω_ns². -/
theorem actual_finite_fixed_genus_second_mean_with_upper (Q:Finset (ℕ×ℕ))(K:ℕ)(hK:0<K)
 (g:ℕ)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 ∃L:ℝ,
  Tendsto (fun m=>∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
   genusCuspMeanContribution M q0 q1 z0.val z1.val f T g m) atTop (𝓝 L) ∧
  L≤(criticalNonsimpleFunctional M f T)^2:=by
 let z:Fin K:=⟨0,hK⟩
 have hz(v:Fin K):v.val=0↔v=z:=by
  constructor
  · intro h;exact Fin.ext h
  · intro h;rw [h]
 have hcollapse(C:ℝ):
  (∑z0:Fin K,∑z1:Fin K,if z0.val=0∧z1.val=0 then C else 0)=C:=by
  simp_rw [hz,ite_and]
  simp
 refine ⟨∑q0∈Q,∑q1∈Q,criticalPairContribution M q0 q1 f T,?_,
  critical_finite_pair_upper_unconditional M W0 Slices N Q f T B hf hpos⟩
 have ht:=tendsto_finsetSum Q (fun q0 _=>tendsto_finsetSum Q (fun q1 _=>
  tendsto_finsetSum Finset.univ (fun z0 _=>tendsto_finsetSum Finset.univ (fun z1 _=>
   genus_cusp_contribution_fixed_genus_tendsto M W0 Slices N q0 q1 (z0:Fin K).val (z1:Fin K).val g f T B hf))))
 simp_rw [hcollapse] at ht
 exact ht

end WP.V5.FixedAHSecond
