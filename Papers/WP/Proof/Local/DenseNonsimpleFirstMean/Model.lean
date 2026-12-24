import Papers.WP.Proof.Local.DenseNonsimpleFirstMean.Sum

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
namespace WP.V5.DenseNonsimpleMean
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.SourceUnbox
open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.NonsimplePatternMean
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OriginalLeadingPattern
open WP.V5.NonsimpleFiniteMean WP.V5.DenseAHMean WP.V5.Stage1.OrbitalEndpoint
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- Genuine complete-model zero of every nonleading source pattern. -/
theorem criticalPatternIntegral_zero {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (hn:¬(h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1))(f:ℝ→ℝ)(T:ℝ):
 criticalPatternIntegral M p h a st f T=0:=by
 unfold criticalPatternIntegral
 simp only [actual_critical_model_shape_zero (G:=G) p h a hn,mul_zero,integral_zero]

variable {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (N:NativeBorderedFamilySource S M)

include W0 S N in
/-- Exactly ONE original labelled planar singleton-cap pattern contributes.
There is no extra automorphism factor or postulated orbit cardinality. -/
theorem actual_pattern_limit_sum (k a:ℕ)(st:WP.Stable 0 (a+k))
(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (∑p:SlotPattern k,criticalPatternIntegral M p 0 a st f T)=
  if _hk:0<k then criticalTypeFunctional M a k st f T else 0:=by
 by_cases hk:0<k
 · rw [dite_eq_left hk]
   let q:=discretePattern k hk
   calc
    _=criticalPatternIntegral M q 0 a st f T:=by
     apply Finset.sum_eq_single q
     · intro p _hp hp
       apply criticalPatternIntegral_zero M p 0 a st
       intro hs
       exact hp (singleton_blocks_eq_discrete p hs.2.1 hs.2.2 hk)
     · intro hn
       exact False.elim (hn (Finset.mem_univ q))
    _=criticalTypeFunctional M a k st f T:=by
     apply actual_critical_planar_integral_eq_type W0 S M N q _ rfl a st f T B hf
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
theorem actual_finite_critical_allocation_eq_omega
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 finiteCriticalAllocation M f T=criticalNonsimpleFunctional M f T:=by
 have hfull(h a k:ℕ):
  (∑p:FullSlotPattern k,if hb:p.blocks.Nonempty then if st:WP.Stable h (a+k) then
    criticalPatternIntegral M (p.exterior hb) h a st f T else 0 else 0)=
  if st:WP.Stable h (a+k) then ∑p:SlotPattern k,criticalPatternIntegral M p h a st f T else 0:=by
  by_cases st:WP.Stable h (a+k)
  · simp only [dite_eq_left st]
    exact FullSlotPattern.sum_complete_eq_exterior (fun p=>criticalPatternIntegral M p h a st f T)
  · simp [st]
 have hOne(k a:Fin (typeRange T)):
  (∑h:Fin (typeRange T),if st:WP.Stable h.val (a.val+k.val) then
    ∑p:SlotPattern k.val,criticalPatternIntegral M p h.val a.val st f T else 0)=
  criticalTypeContribution M (a.val,k.val) f T:=by
  have hL:0<typeRange T:=by unfold typeRange;omega
  rw [Finset.sum_eq_single (⟨0,hL⟩:Fin (typeRange T))]
  · by_cases st:WP.Stable 0 (a.val+k.val)
    · rw [dite_eq_left st,actual_pattern_limit_sum M W0 S N k.val a.val st f T B hf]
      by_cases hk:0<k.val
      · have hh:WP.Stable 0 (a.val+k.val) ∧ 1≤k.val:=⟨st,hk⟩
        simp only [dite_eq_left hk,criticalTypeContribution,dite_eq_left hh]
      · simp only [dite_eq_right hk,criticalTypeContribution,dite_eq_right (by omega:¬(WP.Stable 0 (a.val+k.val) ∧ 1≤k.val))]
    · have hh:¬(WP.Stable 0 (a.val+k.val) ∧ 1≤k.val):=fun h=>st h.1
      simp only [dite_eq_right st,criticalTypeContribution,dite_eq_right hh]
  · intro h _hh hne
    by_cases st:WP.Stable h.val (a.val+k.val)
    · rw [dite_eq_left st]
      apply Finset.sum_eq_zero
      intro p _hp
      apply criticalPatternIntegral_zero M p h.val a.val st
      intro hs
      exact hne (Fin.ext hs.1)
    · simp only [dite_eq_right st]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))
 have hreg:=WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 S M N
 rw [criticalNonsimple_eq_finite M hreg f T B hf]
 unfold finiteCriticalAllocation
 simp_rw [hfull]
 have he:(∑k:Fin (typeRange T),∑h:Fin (typeRange T),∑a:Fin (typeRange T),
    if st:WP.Stable h.val (a.val+k.val) then
     ∑p:SlotPattern k.val,criticalPatternIntegral M p h.val a.val st f T else 0)=
   ∑k:Fin (typeRange T),∑a:Fin (typeRange T),criticalTypeContribution M (a.val,k.val) f T:=by
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _=>hOne k a)
 rw [he]
 change (∑k:Fin (typeRange T),∑a:Fin (typeRange T),criticalTypeContribution M (a.val,k.val) f T)=
  ∑q∈(Finset.range (typeRange T)).product (Finset.range (typeRange T)),criticalTypeContribution M q f T
 calc
  _=∑k∈Finset.range (typeRange T),∑a:Fin (typeRange T),criticalTypeContribution M (a.val,k) f T:=
   Fin.sum_univ_eq_sum_range (fun k:ℕ=>∑a:Fin (typeRange T),criticalTypeContribution M (a.val,k) f T) _
  _=∑k∈Finset.range (typeRange T),∑a∈Finset.range (typeRange T),criticalTypeContribution M (a,k) f T:=by
   apply Finset.sum_congr rfl
   intro k _
   exact Fin.sum_univ_eq_sum_range (fun a:ℕ=>criticalTypeContribution M (a,k) f T) _
  _=∑a∈Finset.range (typeRange T),∑k∈Finset.range (typeRange T),criticalTypeContribution M (a,k) f T:=Finset.sum_comm
  _=_:=(Finset.sum_product _ _ (fun q:ℕ×ℕ=>criticalTypeContribution M q f T)).symm

end WP.V5.DenseNonsimpleMean
