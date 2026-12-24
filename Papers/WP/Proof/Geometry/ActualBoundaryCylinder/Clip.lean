import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.CuspData
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding

/-! OWN finite-band extraction inside a genuine whole half-cylinder.
A compact closed-loop trace is placed in an ACTUAL embedded annulus with
its original once-parametrized zero boundary, not a freely chosen loop. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
namespace WP.V5.Stage1.BoundaryCylinder
open WP.External.ShortLoopStraighteningGeometry WP.Critical.PantsCluster
open WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.StrongTrace

/-- Reparametrize the genuine zero circle to the ORIGINAL simple loop. -/
theorem exists_zero_reparam {X:Type*} [MetricSpace X]
    (f:ClosedLoop X) (hf:f.Simple) (C:Set X)
    (e:(LoopCircle×Ici (0:ℝ))≃ₜC)
    (hz:Set.range (fun z:LoopCircle=>(e (z,⟨0,by simp⟩)).val)=f.trace) :
    ∃r:LoopCircle≃ₜLoopCircle,∀z,(e (r z,⟨0,by simp⟩)).val=f.circleMap z := by
  let ff:LoopCircle→f.trace:=fun z=>⟨f.circleMap z,by
    rw [←loop_circleMap_range_eq_trace f];exact ⟨z,rfl⟩⟩
  have hfc:Continuous ff:=f.circleMap.continuous.subtype_mk _
  have hfi:Function.Injective ff:=by
    intro a b hab
    exact circleMap_injective_of_simple f hf (congrArg Subtype.val hab)
  have hfs:Function.Surjective ff:=by
    intro p
    have hp:p.val∈Set.range f.circleMap:=by
      simpa only [loop_circleMap_range_eq_trace] using p.property
    obtain ⟨z,hz⟩:=hp
    exact ⟨z,Subtype.ext hz⟩
  let ef:LoopCircle≃ₜf.trace:=
    (Equiv.ofBijective ff ⟨hfi,hfs⟩).toHomeomorphOfContinuousClosed hfc hfc.isClosedMap
  let zz:LoopCircle→f.trace:=fun z=>⟨(e (z,⟨0,by simp⟩)).val,by rw [←hz];exact ⟨z,rfl⟩⟩
  have hzc:Continuous zz:=(continuous_subtype_val.comp
    (e.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  have hzi:Function.Injective zz:=by
    intro a b hab
    have hh:(e (a,⟨0,by simp⟩)).val=(e (b,⟨0,by simp⟩)).val:=
      congrArg (fun x:f.trace=>x.val) hab
    have he:e (a,⟨0,by simp⟩)=e (b,⟨0,by simp⟩):=Subtype.ext hh
    exact congrArg Prod.fst (e.injective he)
  have hzs:Function.Surjective zz:=by
    intro p
    have hp:p.val∈Set.range (fun z:LoopCircle=>(e (z,⟨0,by simp⟩)).val):=by
      simpa only [hz] using p.property
    obtain ⟨z,hz⟩:=hp
    exact ⟨z,Subtype.ext hz⟩
  let ez:LoopCircle≃ₜf.trace:=
    (Equiv.ofBijective zz ⟨hzi,hzs⟩).toHomeomorphOfContinuousClosed hzc hzc.isClosedMap
  refine ⟨ef.trans ez.symm,?_⟩
  intro z
  have h:ez ((ef.trans ez.symm) z)=ef z:=ez.apply_symm_apply (ef z)
  exact congrArg Subtype.val h

/-- An arbitrary compact closed-loop trace contained in the WHOLE cylinder
is contained in one actual finite annulus starting at f itself. -/
theorem exists_containing_annulus {X:Type*} [MetricSpace X]
    (f:ClosedLoop X) (hf:f.Simple) (C:Set X)
    (e:(LoopCircle×Ici (0:ℝ))≃ₜC)
    (hz:Set.range (fun z:LoopCircle=>(e (z,⟨0,by simp⟩)).val)=f.trace)
    (d:ClosedLoop X) (hd:d.trace⊆C) :
    ∃g:ClosedLoop X,∃A:AnnulusBetween f g,d.trace⊆Set.range A.map := by
  obtain ⟨r,hr⟩:=exists_zero_reparam f hf C e hz
  let p:unitInterval→C:=fun t=>⟨d.map t,hd ⟨t,rfl⟩⟩
  have hpc:Continuous p:=d.map.continuous.subtype_mk _
  let height:unitInterval→ℝ:=fun t=>(e.symm (p t)).2.val
  have hhc:Continuous height:=continuous_subtype_val.comp
    (continuous_snd.comp (e.symm.continuous.comp hpc))
  obtain ⟨M,hM⟩:=(isCompact_range hhc).bddAbove
  let R:ℝ:=max M 0+1
  have hR:0<R:=by dsimp [R];linarith [le_max_right M 0]
  have hbound (t:unitInterval):height t≤R:=
    (hM (mem_range_self t)).trans (by dsimp [R];linarith [le_max_left M 0])
  let g0:C(LoopCircle,X):=⟨fun z=>(e (r z,⟨R,hR.le⟩)).val,
    continuous_subtype_val.comp (e.continuous.comp (r.continuous.prodMk continuous_const))⟩
  let g:=circleLoop g0
  let A:AnnulusBetween f g:={
    map:=⟨fun q=>(e (r q.1,⟨R*(q.2:ℝ),mul_nonneg hR.le q.2.property.1⟩)).val,
      continuous_subtype_val.comp (e.continuous.comp
        ((r.continuous.comp continuous_fst).prodMk (by fun_prop)))⟩
    injective:=by
      intro a b hab
      have he:=e.injective (Subtype.ext hab)
      have hz:r a.1=r b.1:=congrArg Prod.fst he
      have ht:R*(a.2:ℝ)=R*(b.2:ℝ):=congrArg (fun q=>q.2.val) he
      exact Prod.ext (r.injective hz) (Subtype.ext (mul_left_cancel₀ hR.ne' ht))
    endReparam:=Homeomorph.refl _
    boundary_zero:=by
      intro z
      change (e (r z,⟨R*(0:ℝ),_⟩)).val=f.circleMap z
      simpa only [mul_zero] using hr z
    boundary_one:=by
      intro z
      change (e (r z,⟨R*(1:ℝ),_⟩)).val=(circleLoop g0).circleMap z
      rw [circleLoop_circleMap]
      change (e (r z,⟨R*(1:ℝ),_⟩)).val=(e (r z,⟨R,hR.le⟩)).val
      simp only [mul_one] }
  refine ⟨g,A,?_⟩
  rintro y ⟨t,rfl⟩
  let q:=e.symm (p t)
  let s:unitInterval:=⟨q.2.val/R,div_nonneg q.2.property hR.le,
    (div_le_one hR).mpr (hbound t)⟩
  refine ⟨(r.symm q.1,s),?_⟩
  change (e (r (r.symm q.1),⟨R*(s:ℝ),_⟩)).val=d.map t
  have hs:R*(s:ℝ)=q.2.val:=by dsimp [s];field_simp
  simp only [r.apply_symm_apply,hs]
  exact congrArg Subtype.val (e.apply_symm_apply (p t))

end WP.V5.Stage1.BoundaryCylinder
