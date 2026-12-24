import Papers.WP.Proof.Local.OriginalLeadingPattern.Amplitude
import Papers.WP.Proof.Local.OriginalLeadingPattern.Slots
import Papers.WP.Proof.Local.OriginalLeadingPattern.Kernel

/-! Exact leading source density in original physical slot labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.OriginalLeadingPattern
open Set WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.RootRegularity WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.RootFunctional WP.V5.Spectral
open WP.Task2.CoefficientsWindows
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{k:ℕ}(p:SlotPattern k)
 (hb:∀b∈p.blocks,b.card=1)

abbrev Outside:Type:={v:Fin (Fintype.card (Vertex p))//v∈Finset.univ.erase (root p)}

def capOutside (v:Outside p)(i:Fin (capVertices {root p} v.val).card):Outside p:=
 ⟨(capEnum (skeleton p) {root p} v.val i).val,by
  have hh:=(capEnum (skeleton p) {root p} v.val i).property
  exact Finset.mem_erase.mpr ⟨by
   exact (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hh).2).2),Finset.mem_univ _⟩⟩

lemma capOutside_ne (v:Outside p)(i:Fin (capVertices {root p} v.val).card):
 (capOutside p v i).val≠v.val:=
 (Finset.mem_erase.mp (capEnum (skeleton p) {root p} v.val i).property).1

def capSlotEquiv (hp:p.pairs=∅)(v:Outside p):
 Fin (capVertices {root p} v.val).card≃
 {i:Fin k//i∈Finset.univ.erase (outsideSlotEquiv p hb hp v)}:=
 Equiv.ofBijective (fun i=>⟨outsideSlotEquiv p hb hp (capOutside p v i),
  Finset.mem_erase.mpr ⟨by
   intro he
   exact capOutside_ne p v i (congrArg Subtype.val ((outsideSlotEquiv p hb hp).injective he)),Finset.mem_univ _⟩⟩) ⟨by
   intro i j he
   apply (capEnum (skeleton p) {root p} v.val).injective
   apply Subtype.ext
   have hs:outsideSlotEquiv p hb hp (capOutside p v i)=outsideSlotEquiv p hb hp (capOutside p v j):=
    congrArg (fun s:{i:Fin k//i∈Finset.univ.erase (outsideSlotEquiv p hb hp v)}=>s.val) he
   exact congrArg (fun w:Outside p=>w.val) ((outsideSlotEquiv p hb hp).injective hs),by
   intro s
   let w:Outside p:=(outsideSlotEquiv p hb hp).symm s.val
   have hw:w.val≠v.val:=by
    intro he
    have he':w=v:=Subtype.ext he
    have hbad:s.val=outsideSlotEquiv p hb hp v:=by
     calc
      _=outsideSlotEquiv p hb hp w:=((outsideSlotEquiv p hb hp).apply_symm_apply s.val).symm
      _=outsideSlotEquiv p hb hp v:=congrArg (outsideSlotEquiv p hb hp) he'
    exact (Finset.mem_erase.mp s.property).1 hbad
   have hm:w.val∈capVertices {root p} v.val:=Finset.mem_erase.mpr
    ⟨hw,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by
     exact Finset.notMem_singleton.mpr (Finset.mem_erase.mp w.property).1⟩⟩
   refine ⟨(capEnum (skeleton p) {root p} v.val).symm ⟨w.val,hm⟩,?_⟩
   apply Subtype.ext
   change outsideSlotEquiv p hb hp
    ⟨((capEnum (skeleton p) {root p} v.val) ((capEnum (skeleton p) {root p} v.val).symm ⟨w.val,hm⟩)).val,_⟩=s.val
   simp only [Equiv.apply_symm_apply]
   exact (outsideSlotEquiv p hb hp).apply_symm_apply s.val⟩

/-- The actual finite cap product uses every original slot except the
selected parent slot, exactly once. -/
theorem cap_slot_product (hp:p.pairs=∅)(v:Outside p)(K:Fin k→ℝ):
 (∏i:Fin (capVertices {root p} v.val).card,K (outsideSlotEquiv p hb hp (capOutside p v i)))=
  ∏s∈Finset.univ.erase (outsideSlotEquiv p hb hp v),K s:=by
 have hh:=Equiv.prod_comp (capSlotEquiv p hb hp v) (fun s=>K s.val)
 rw [Finset.prod_coe_sort] at hh
 exact hh

/-- Literal planar cap product in ORIGINAL slot order. -/
theorem candidate_cap_product_original_slots (hp:p.pairs=∅)(v:Outside p)
 (y:PositiveLengths (Fintype.card p.Edge))(lam:ℝ)(hlam:0<lam):
 capProductValue P G (capVertices {root p} v.val).card (capDegrees (skeleton p) {root p} v.val)
  (capLengths (skeleton p) {root p} v.val y.val) (WP.XR (WP.densityY lam))=
 ∏s∈Finset.univ.erase (outsideSlotEquiv p hb hp v),
  (planarCapSeries P G ((sourceRootLengths p y).val s) (WP.XR (WP.densityY lam))).re:=by
 have hv:=source_outside_is_candidate p hp hb v.val (Finset.mem_erase.mp v.property).1
 rw [actual_candidate_caps_planar p v.val hv y lam hlam]
 rw [←cap_slot_product p hb hp v (fun s=>(planarCapSeries P G ((sourceRootLengths p y).val s) (WP.XR (WP.densityY lam))).re)]
 apply Finset.prod_congr rfl
 intro i _hi
 exact congrArg (fun L:ℝ=>(planarCapSeries P G L (WP.XR (WP.densityY lam))).re)
  (outside_physical_length p hb hp y.val (capOutside p v i) _)

/-- Parent boundary profile is evaluated at precisely its original slot. -/
theorem candidate_profile_original_slot (hp:p.pairs=∅)(v:Outside p)
 (y:PositiveLengths (Fintype.card p.Edge))(Y:ℝ):
 (∏i,WP.boundaryFactor Y (physicalLengths (skeleton p) y.val v.val i))=
 WP.boundaryFactor Y ((sourceRootLengths p y).val (outsideSlotEquiv p hb hp v)):=by
 have he:∀i,physicalLengths (skeleton p) y.val v.val i=
  (sourceRootLengths p y).val (outsideSlotEquiv p hb hp v):=
  outside_physical_length p hb hp y.val v
 simp_rw [he]
 rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
  source_outside_degree_one p hb v.val (Finset.mem_erase.mp v.property).1,pow_one]

include hb in
/-- The SAME actual signed root model is exactly the printed planar
P/x/K_x density, in its original labelled physical slots. This formula
keeps the outer 1/k! in the original full source sum. -/
theorem original_planar_signed_density (hp:p.pairs=∅)(F:FibreFamily G)
 (a:ℕ)(st:WP.Stable 0 (a+k))(y:PositiveLengths (Fintype.card p.Edge))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 (sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   wpVolume G 0 (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
 fixedModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) lam y.val=
 (sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   (2*Real.pi^2)^(a+k-3))*
  ((WP.XR (WP.densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
  (∑s:Fin k,WP.boundaryFactor (WP.densityY lam) ((sourceRootLengths p y).val s)*
    ∏i∈Finset.univ.erase s,(planarCapSeries P G ((sourceRootLengths p y).val i) (WP.XR (WP.densityY lam))).re):=by
 let C:ℝ:=(sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   (2*Real.pi^2)^(a+k-3))*
  ((WP.XR (WP.densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))
 let K:=fun s:Fin k=>(planarCapSeries P G ((sourceRootLengths p y).val s) (WP.XR (WP.densityY lam))).re
 let W:Fin (Fintype.card (Vertex p))→ℝ:=fun v=>
  (sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   wpVolume G 0 (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
  (fixedAmplitude P G (skeleton p) {root p} (fun _=>0) (fun _=>a) v lam y.val*
   capProductValue P G (capVertices {root p} v).card (capDegrees (skeleton p) {root p} v)
    (capLengths (skeleton p) {root p} v y.val) (WP.XR (WP.densityY lam)))

 calc
  _=∑v:Outside p,
    ((sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
      wpVolume G 0 (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
     fixedAmplitude P G (skeleton p) {root p} (fun _=>0) (fun _=>a) v.val lam y.val)*
      capProductValue P G (capVertices {root p} v.val).card (capDegrees (skeleton p) {root p} v.val)
       (capLengths (skeleton p) {root p} v.val y.val) (WP.XR (WP.densityY lam)):=by
        rw [original_fixed_model_all_parents p hp hb,Finset.mul_sum]
        have hh:=Finset.sum_coe_sort (Finset.univ.erase (root p)) W
        simpa only [W,mul_assoc] using hh.symm
  _=∑v:Outside p,C*(WP.boundaryFactor (WP.densityY lam)
      ((sourceRootLengths p y).val (outsideSlotEquiv p hb hp v))*
      ∏s∈Finset.univ.erase (outsideSlotEquiv p hb hp v),K s):=by
       apply Finset.sum_congr rfl
       intro v _hv
       have hv:=source_outside_is_candidate p hp hb v.val (Finset.mem_erase.mp v.property).1
       rw [actual_candidate_root_P_rebase p F a st y R hR j hj f v.val hv lam,
         candidate_profile_original_slot p hb hp v y (WP.densityY lam),
         candidate_cap_product_original_slots p hb hp v y lam hlam]
       dsimp only [C,K]
       ring
  _=C*(∑s:Fin k,WP.boundaryFactor (WP.densityY lam) ((sourceRootLengths p y).val s)*
    ∏i∈Finset.univ.erase s,K i):=by
      rw [←Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (outsideSlotEquiv p hb hp)
       (fun s:Fin k=>WP.boundaryFactor (WP.densityY lam) ((sourceRootLengths p y).val s)*
         ∏i∈Finset.univ.erase s,K i)
  _=_:=rfl

end WP.V5.OriginalLeadingPattern
