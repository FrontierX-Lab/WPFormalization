import Papers.WP.Proof.Local.NonsimpleFiniteMean.Sum

/-! The complete finite original AH allocation sum reduces to the ONE
actual canonical Omega_ns, not a surrogate or an assumed mean formula. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.NonsimpleFiniteMean
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.SourceUnbox
open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.NonsimplePatternMean
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OriginalLeadingPattern
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- Genuine complete-model zero of every nonleading source pattern. -/
theorem patternLimit_zero {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (hn:¬(h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1))(lam:ℝ)(f:ℝ→ℝ)(T:ℝ):
 patternLimit M p h a st lam f T=0:=by
 unfold patternLimit
 simp only [original_fixed_model_zero p h a hn,mul_zero,integral_zero]

variable {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (N:NativeBorderedFamilySource S M)

include W0 S N in
/-- Exactly ONE original labelled planar singleton-cap pattern contributes.
There is no extra automorphism factor or postulated orbit cardinality. -/
theorem actual_pattern_limit_sum (k a:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (∑p:SlotPattern k,patternLimit M p 0 a st lam f T)=
  if _hk:0<k then typeFunctional M a k st lam f T else 0:=by
 by_cases hk:0<k
 · rw [dite_eq_left hk]
   let q:=discretePattern k hk
   calc
    _=patternLimit M q 0 a st lam f T:=by
     apply Finset.sum_eq_single q
     · intro p _hp hp
       apply patternLimit_zero M p 0 a st
       intro hs
       exact hp (singleton_blocks_eq_discrete p hs.2.1 hs.2.2 hk)
     · intro hn
       exact False.elim (hn (Finset.mem_univ q))
    _=typeFunctional M a k st lam f T:=by
     apply actual_planar_model_integral_eq_type M q _ W0 S N rfl a st lam hlam f T B hf
     intro b hb
     obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hb
     exact Finset.card_singleton i
 · rw [dite_eq_right hk]
   apply Finset.sum_eq_zero
   intro p _hp
   exact False.elim (hk (pattern_order_pos p))

include W0 S N in
/-- Every original finite h/a/k/full-pattern index is retained. Its leading
classification and genuine intrinsic finite support yield exactly the
canonical all-(a,k) nonsimple orbital functional. -/
theorem actual_finite_allocation_limit_eq_omega (lam:ℝ)(hlam:0<lam)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 finiteAllocationLimit M lam f T=nonsimpleFunctional M lam f T:=by
 have hfull(h a k:ℕ):
  (∑p:FullSlotPattern k,if hb:p.blocks.Nonempty then if st:WP.Stable h (a+k) then
    patternLimit M (p.exterior hb) h a st lam f T else 0 else 0)=
  if st:WP.Stable h (a+k) then ∑p:SlotPattern k,patternLimit M p h a st lam f T else 0:=by
  by_cases st:WP.Stable h (a+k)
  · simp only [dite_eq_left st]
    exact FullSlotPattern.sum_complete_eq_exterior (fun p=>patternLimit M p h a st lam f T)
  · simp [st]
 have hOne(k a:Fin (typeRange T)):
  (∑h:Fin (typeRange T),if st:WP.Stable h.val (a.val+k.val) then
    ∑p:SlotPattern k.val,patternLimit M p h.val a.val st lam f T else 0)=
  typeContribution M (a.val,k.val) lam f T:=by
  have hL:0<typeRange T:=by unfold typeRange;omega
  rw [Finset.sum_eq_single (⟨0,hL⟩:Fin (typeRange T))]
  · by_cases st:WP.Stable 0 (a.val+k.val)
    · rw [dite_eq_left st,actual_pattern_limit_sum M W0 S N k.val a.val st lam hlam f T B hf]
      by_cases hk:0<k.val
      · have hh:WP.Stable 0 (a.val+k.val) ∧ 1≤k.val:=⟨st,hk⟩
        simp only [dite_eq_left hk,typeContribution,dite_eq_left hh]
      · simp only [dite_eq_right hk,typeContribution,dite_eq_right (by omega:¬(WP.Stable 0 (a.val+k.val) ∧ 1≤k.val))]
    · have hh:¬(WP.Stable 0 (a.val+k.val) ∧ 1≤k.val):=fun h=>st h.1
      simp only [dite_eq_right st,typeContribution,dite_eq_right hh]
  · intro h _hh hne
    by_cases st:WP.Stable h.val (a.val+k.val)
    · rw [dite_eq_left st]
      apply Finset.sum_eq_zero
      intro p _hp
      apply patternLimit_zero M p h.val a.val st
      intro hs
      exact hne (Fin.ext hs.1)
    · simp only [dite_eq_right st]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))
 have hreg:=WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 S M N
 rw [nonsimpleFunctional_eq_finite M hreg f T B hf lam]
 unfold finiteAllocationLimit
 simp_rw [hfull]
 have he:(∑k:Fin (typeRange T),∑h:Fin (typeRange T),∑a:Fin (typeRange T),
    if st:WP.Stable h.val (a.val+k.val) then
     ∑p:SlotPattern k.val,patternLimit M p h.val a.val st lam f T else 0)=
   ∑k:Fin (typeRange T),∑a:Fin (typeRange T),typeContribution M (a.val,k.val) lam f T:=by
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _=>hOne k a)
 rw [he]
 change (∑k:Fin (typeRange T),∑a:Fin (typeRange T),typeContribution M (a.val,k.val) lam f T)=
  ∑q∈(Finset.range (typeRange T)).product (Finset.range (typeRange T)),typeContribution M q lam f T
 calc
  _=∑k∈Finset.range (typeRange T),∑a:Fin (typeRange T),typeContribution M (a.val,k) lam f T:=
   Fin.sum_univ_eq_sum_range (fun k:ℕ=>∑a:Fin (typeRange T),typeContribution M (a.val,k) lam f T) _
  _=∑k∈Finset.range (typeRange T),∑a∈Finset.range (typeRange T),typeContribution M (a,k) lam f T:=by
   apply Finset.sum_congr rfl
   intro k _
   exact Fin.sum_univ_eq_sum_range (fun a:ℕ=>typeContribution M (a,k) lam f T) _
  _=∑a∈Finset.range (typeRange T),∑k∈Finset.range (typeRange T),typeContribution M (a,k) lam f T:=Finset.sum_comm
  _=_:=(Finset.sum_product _ _ (fun q:ℕ×ℕ=>typeContribution M q lam f T)).symm

include W0 S N in
/-- All-pattern actual AH numerical first mean. It has the SAME original
Omega_ns, with every finite genus/cusp/full-pattern allocation and all
positive repetitions. The ambient WP expectation/recording link is separate. -/
theorem actual_finite_nonsimple_mean
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>finiteAllocationMean M (gs m) (ns m) f T) atTop
  (𝓝 (nonsimpleFunctional M lam f T)):=by
 rw [←actual_finite_allocation_limit_eq_omega M W0 S N lam hlam f T B hf]
 exact actual_finite_allocation_mean M W0 S N gs ns hg lam hlam hd f T B hf

end WP.V5.NonsimpleFiniteMean
