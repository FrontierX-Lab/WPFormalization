import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Mean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.CompleteMean WP.V5.Stage1.PositivePairSource
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2"=>twoRootSkeleton p (Equiv.refl _)

private theorem first_contains_edge (e:Fin (Fintype.card p.Edge))(b:Fin 2)
 (he:(S2).edgeVertex (e,b)=selectedRoots p 0)(y:PositiveLengths (Fintype.card p.Edge)):
 ∃i:Fin k1,(firstSourceLengths p y).val i=y.val e:=by
 let sigma:Fin 0→Fin (Fintype.card (Vertex p)+1):=Fin.elim0
 let lab:=independentFirstLab p (Equiv.refl _) (fun _=>0) sigma
 obtain ⟨i,hi⟩:=lab.surjective ⟨(e,b),he⟩
 refine ⟨i,?_⟩
 have hv:=WP.V5.Stage1.PairKernelFold.independent_first_source_vector p (Equiv.refl _) (fun _=>0) sigma y
 have hy:positiveLengthEquiv (Equiv.refl _).symm y=y:=by apply Subtype.ext;rfl
 rw [hy] at hv
 rw [hv]
 change y.val (lab i).val.1=y.val e
 rw [hi]

private theorem second_contains_edge (e:Fin (Fintype.card p.Edge))(b:Fin 2)
 (he:(S2).edgeVertex (e,b)=selectedRoots p 1)(y:PositiveLengths (Fintype.card p.Edge)):
 ∃i:Fin k2,(secondSourceLengths p y).val i=y.val e:=by
 let sigma:Fin 0→Fin (Fintype.card (Vertex p)+1):=Fin.elim0
 let lab:=independentSecondLab p (Equiv.refl _) (fun _=>0) sigma
 obtain ⟨i,hi⟩:=lab.surjective ⟨(e,b),he⟩
 refine ⟨i,?_⟩
 have hv:=WP.V5.Stage1.PairKernelFold.independent_second_source_vector p (Equiv.refl _) (fun _=>0) sigma y
 have hy:positiveLengthEquiv (Equiv.refl _).symm y=y:=by apply Subtype.ext;rfl
 rw [hy] at hv
 rw [hv]
 change y.val (lab i).val.1=y.val e
 rw [hi]

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Every physical edge meets one of the TWO actual roots. A long shared
seam or loop side therefore kills a genuine root AH average. -/
theorem actual_weight_zero_off_box
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(y:PositiveLengths (Fintype.card p.Edge))
 (hy:y∉physicalBox (Fintype.card p.Edge) (2*T)):
 actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y=0:=by
 have hn:¬∀e,y.val e≤2*T:=hy
 obtain ⟨e,he⟩:=not_forall.mp hn
 obtain ⟨b,hb⟩:∃b:Fin 2,(S2).edgeVertex (e,b)∈roots p:=by
  rcases edge_cover p e with h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
 simp only [roots,Finset.mem_insert,Finset.mem_singleton] at hb
 have hr:=Classical.intrinsic_fibre_source W0 Slices M N
 rcases hb with hb|hb
 · obtain ⟨i,hi⟩:=first_contains_edge p e b hb y
   have hs:(firstSourceLengths p y).val i≤∑j,(firstSourceLengths p y).val j:=
    Finset.single_le_sum (fun j _=>((firstSourceLengths p y).property j).le) (Finset.mem_univ i)
   rw [hi] at hs
   have hz:=((hr.choose_spec.2 g0 a0 k1 st0 hk0 f T B hf).2
    (firstSourceLengths p y).val (firstSourceLengths p y).property).2.2.1 ((lt_of_not_ge he).trans_le hs)
   simp only [actualRootWeight,hz,zero_mul]
 · obtain ⟨i,hi⟩:=second_contains_edge p e b hb y
   have hs:(secondSourceLengths p y).val i≤∑j,(secondSourceLengths p y).val j:=
    Finset.single_le_sum (fun j _=>((secondSourceLengths p y).property j).le) (Finset.mem_univ i)
   rw [hi] at hs
   have hz:=((hr.choose_spec.2 g1 a1 k2 st1 hk1 f T B hf).2
    (secondSourceLengths p y).val (secondSourceLengths p y).property).2.2.1 ((lt_of_not_ge he).trans_le hs)
   simp only [actualRootWeight,hz,mul_zero]

include W0 Slices N in
/-- The exact intrinsic area/complexity support bounds every selected
root type, independently of the parent genus, cusps and physical vector. -/
theorem actual_weight_zero_excess_type
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)
 (hHigh:⌊2*T/Real.pi⌋₊+2<2*g0+a0+k1 ∨ ⌊2*T/Real.pi⌋₊+2<2*g1+a1+k2)
 (y:PositiveLengths (Fintype.card p.Edge)):
 actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y=0:=by
 have hr:=Classical.intrinsic_fibre_source W0 Slices M N
 rcases hHigh with h0|h1
 · have hn:⌊2*T/Real.pi⌋₊+1≤carrierComplexity g0 a0 k1:=by unfold carrierComplexity;omega
   have hn':(⌊2*T/Real.pi⌋₊:ℝ)+1≤(carrierComplexity g0 a0 k1:ℝ):=by exact_mod_cast hn
   have hm:2*T/Real.pi<(carrierComplexity g0 a0 k1:ℝ):=
    (Nat.lt_floor_add_one (2*T/Real.pi)).trans_le hn'
   have hz:=((hr.choose_spec.2 g0 a0 k1 st0 hk0 f T B hf).2
    (firstSourceLengths p y).val (firstSourceLengths p y).property).2.2.2 hm
   simp only [actualRootWeight,hz,zero_mul]
 · have hn:⌊2*T/Real.pi⌋₊+1≤carrierComplexity g1 a1 k2:=by unfold carrierComplexity;omega
   have hn':(⌊2*T/Real.pi⌋₊:ℝ)+1≤(carrierComplexity g1 a1 k2:ℝ):=by exact_mod_cast hn
   have hm:2*T/Real.pi<(carrierComplexity g1 a1 k2:ℝ):=
    (Nat.lt_floor_add_one (2*T/Real.pi)).trans_le hn'
   have hz:=((hr.choose_spec.2 g1 a1 k2 st1 hk1 f T B hf).2
    (secondSourceLengths p y).val (secondSourceLengths p y).property).2.2.2 hm
   simp only [actualRootWeight,hz,mul_zero]

include W0 Slices N in
theorem actual_density_box_eq_full
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(g n:ℕ):
 (∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T g n y
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T)))=
 ∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T g n y ∂positiveLengthMeasure:=by
 apply setIntegral_eq_integral_of_forall_compl_eq_zero
 intro y hy
 rw [actualDensity,actual_weight_zero_off_box M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 f T B hf y hy,zero_mul,zero_mul]

include W0 Slices N in
theorem actual_model_box_eq_full
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(lam:ℝ):
 (∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T)))=
 ∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val ∂positiveLengthMeasure:=by
 apply setIntegral_eq_integral_of_forall_compl_eq_zero
 intro y hy
 rw [actual_weight_zero_off_box M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 f T B hf y hy,zero_mul,zero_mul]

include W0 Slices N in
/-- The actual TWO-root FULL-positive-orthant kernel limit. The physical
box is a proved support fact; no box premise remains in the statement. -/
theorem actual_full_second_mean_tendsto (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y
  ∂positiveLengthMeasure)/(gs m:ℝ)^2) atTop
 (𝓝 (lam^2*∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
  fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val ∂positiveLengthMeasure)):=by
 have ht:=actual_second_mean_tendsto M p W0 Slices N hp g0 g1 a0 a1 st0 st1 hk0 hk1 gs ns hg lam hlam hd f T B (2*T) hf (mul_nonneg (by norm_num) hf.1)
 simp_rw [actual_density_box_eq_full M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 f T B hf] at ht
 rw [actual_model_box_eq_full M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 f T B hf lam] at ht
 exact ht

include W0 Slices N in
/-- Actual model and undivided density L1 on the WHOLE positive orthant,
with the latter supplied eventually BEFORE ALL bounded tests. -/
theorem actual_full_integrability (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))(T B:ℝ)(hT:0≤T):
 (∀f:ℝ→ℝ,HuangTest f T B→Integrable (fun y=>
  actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
  fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val) positiveLengthMeasure) ∧
 (∀ᶠm in atTop,∀f:ℝ→ℝ,HuangTest f T B→
  Integrable (actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m)) positiveLengthMeasure):=by
 have hW:0≤2*T:=by positivity
 constructor
 · intro f hf
   have hi:=(actual_normalized_mean_uniform M p W0 Slices N hp g0 g1 a0 a1 st0 st1 hk0 hk1 gs ns hg lam hlam hd T B (2*T) hW).1 f hf
   apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s:=physicalBox (Fintype.card p.Edge) (2*T)) hi
   intro y hy
   dsimp only
   rw [actual_weight_zero_off_box M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 f T B hf y hy,zero_mul,zero_mul]
 · filter_upwards [eventually_actual_density_integrable M p W0 Slices N hp g0 g1 a0 a1 st0 st1 hk0 hk1 gs ns hg lam hlam hd T B (2*T) hW] with m hm
   intro f hf
   apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s:=physicalBox (Fintype.card p.Edge) (2*T)) (hm f hf)
   intro y hy
   rw [actualDensity,actual_weight_zero_off_box M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 f T B hf y hy,zero_mul,zero_mul]

end WP.V5.OrbitalS2
