import Papers.WP.Proof.Local.OriginalPlanarLimit.Pattern

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical BigOperators
namespace WP.V5.PlanarLimit
open WP.External WP.V5.Local WP.V5.RawFibre WP.V5.CompleteMean
open WP.V5.OriginalLeadingPattern WP.V5.NativeRootBudget WP.V5.SourceUnbox
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

/-- The full original finite pattern sum has ONE labelled discrete leading
pattern. No quotient/cardinality is postulated and no extra factor appears. -/
theorem planar_pattern_sum (F:FibreFamily G)(k a:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 (∑p:SlotPattern k,fixedPatternIntegral F p 0 a st lam R hR j hj f)=
 if _hk:0<k then planarTypeIntegral F a k st lam R hR j hj f else 0:=by
 by_cases hk:0<k
 · rw [dite_eq_left hk]
   let q:=discretePattern k hk
   calc
    _=fixedPatternIntegral F q 0 a st lam R hR j hj f:=by
      apply Finset.sum_eq_single q
      · intro p _hp hp
        apply fixed_pattern_integral_zero F p 0 a st
        intro hs
        exact hp (singleton_blocks_eq_discrete p hs.2.1 hs.2.2 hk)
      · intro hn
        exact False.elim (hn (Finset.mem_univ q))
    _=planarTypeIntegral F a k st lam R hR j hj f:=by
      apply fixed_pattern_integral_planar F q rfl _ a st lam hlam
      intro b hb
      obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hb
      exact Finset.card_singleton i
 · rw [dite_eq_right hk]
   apply Finset.sum_eq_zero
   intro p _hp
   exact False.elim (hk (pattern_order_pos p))

def planarFiniteFormula (F:FibreFamily G)(lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
  ∑a:Fin (rootCap R j+3),if a.val+k.val≤rootCap R j+2 then
   if _hk:0<k.val then if st:WP.Stable 0 (a.val+k.val) then
    planarTypeIntegral F a.val k.val st lam R hR j hj f else 0 else 0 else 0

/-- Complete original h0/a/k/FullSlotPattern sum becomes the exact printed
planar P/x/K_x integral with its SAME 1/k!, 1/a! and ONE slot Jacobian.
The original finite support budget is kept explicit. -/
theorem fixed_full_formula_planar (F:FibreFamily G)(lam:ℝ)(hlam:0<lam)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fixedFullFormula F lam R hR j hj f=planarFiniteFormula F lam R hR j hj f:=by
 have hfull(h a k:ℕ):
  (∑p:FullSlotPattern k,if hb:p.blocks.Nonempty then if st:WP.Stable h (a+k) then
   fixedPatternIntegral F (p.exterior hb) h a st lam R hR j hj f else 0 else 0)=
  if st:WP.Stable h (a+k) then ∑p:SlotPattern k,fixedPatternIntegral F p h a st lam R hR j hj f else 0:=by
   by_cases st:WP.Stable h (a+k)
   · simp only [dite_eq_left st]
     exact FullSlotPattern.sum_complete_eq_exterior (fun p=>fixedPatternIntegral F p h a st lam R hR j hj f)
   · simp [st]
 unfold fixedFullFormula planarFiniteFormula
 simp_rw [hfull]
 apply Finset.sum_congr rfl
 intro k _hk
 congr 1
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro a _ha
 calc
  _=(if a.val+k.val≤rootCap R j+2 then
    if st:WP.Stable 0 (a.val+k.val) then
     ∑p:SlotPattern k.val,fixedPatternIntegral F p 0 a.val st lam R hR j hj f else 0 else 0):=by
    rw [Finset.sum_eq_single (0:Fin (rootCap R j+3))]
    · simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add]
    · intro h _hh hne
      by_cases hb:2*h.val+a.val+k.val≤rootCap R j+2
      · rw [ite_eq_left hb]
        by_cases st:WP.Stable h.val (a.val+k.val)
        · rw [dite_eq_left st]
          apply Finset.sum_eq_zero
          intro p _hp
          apply fixed_pattern_integral_zero F p h.val a.val st
          intro hs
          exact hne (Fin.ext hs.1)
        · simp only [dite_eq_right st]
      · simp only [ite_eq_right hb]
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  _=_:=by
    by_cases hb:a.val+k.val≤rootCap R j+2
    · rw [ite_eq_left hb,ite_eq_left hb]
      by_cases st:WP.Stable 0 (a.val+k.val)
      · rw [dite_eq_left st]
        rw [planar_pattern_sum F k.val a.val st lam hlam R hR j hj f]
        by_cases hk:0<k.val <;> simp [hk,st]
      · by_cases hk:0<k.val <;> simp [hk,st]
    · simp only [ite_eq_right hb]

end WP.V5.PlanarLimit
