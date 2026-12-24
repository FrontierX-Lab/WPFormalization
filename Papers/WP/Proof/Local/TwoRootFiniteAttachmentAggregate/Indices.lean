import Papers.WP.Proof.Local.TwoRootFiniteAttachmentAggregate.Terms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairFiniteAttachment
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.LeadingLimit WP.V5.Stage1.PairSourceLeading
open WP.V5.CutEdgeReindex WP.V5.Stage1.JointPositiveKernel
open WP.V5.GenuineChildCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

theorem indexTerm_zero_of_nonzero_genus (F:FibreFamily G)(M:ℕ)
    {k1 k2:ℕ}(p:SlotPattern (k1+k2))(tg tc:Fin 2→Fin (M+3))
    (ht:tg≠fun _=>0)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):
    indexTerm F M p (tg,tc) R S hR hS j k hj hk f q lam W=0 := by
  unfold indexTerm
  dsimp only
  split_ifs with hs
  · have hz (x:PositiveLengths (Fintype.card (SlotPattern.Edge p))) :
        fixedModel P G (twoRootSkeleton p (Equiv.refl _)) (roots p)
          (rootLabels p (tg 0).val (tg 1).val)
          (rootLabels p (tc 0).val (tc 1).val) lam x.val=0:=
      two_root_fixed_model_zero_of_nonzero_genus_index P G p tg ht _ lam x.val
    simp only [modelIntegral,show ({selectedRoots p 0,selectedRoots p 1}:Finset _)=roots p from rfl,
      hz,ENNReal.ofReal_zero,mul_zero,zero_mul,lintegral_zero]
  · rfl

/-- All nonzero genus indices vanish, leaving coefficient ONE at genus0.
There is no cardinality factor for the inherited genus index box. -/
theorem index_sum_eq_planar (F:FibreFamily G)(M:ℕ)
    {k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):
    (∑t,indexTerm F M p t R S hR hS j k hj hk f q lam W)=
      ∑tc:Fin 2→Fin (M+3),indexTerm F M p ((fun _=>0),tc) R S hR hS j k hj hk f q lam W := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tc _htc
  exact genus_index_sum_eq_zero_index _ (fun tg ht=>
    indexTerm_zero_of_nonzero_genus F M p tg tc ht R S hR hS j k hj hk f q lam W)

/-- The ordered cusp function has exactly its two ordered coordinate values.
No root flip or extra factor2 is introduced. -/
theorem sum_two_coordinates {N:ℕ}(f:(Fin 2→Fin N)→ℝ≥0∞):
    (∑t,f t)=∑a0:Fin N,∑a1:Fin N,f ![a0,a1] := by
  change (∑t,f t)=∑a0:Fin N,∑a1:Fin N,f ((finTwoArrowEquiv (Fin N)).symm (a0,a1))
  calc
    _=(∑t:Fin N×Fin N,f ((finTwoArrowEquiv (Fin N)).symm t)):=
      ((finTwoArrowEquiv (Fin N)).symm.sum_comp f).symm
    _=_:=Fintype.sum_prod_type _

end WP.V5.Stage1.PairFiniteAttachment
