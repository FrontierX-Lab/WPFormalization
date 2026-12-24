import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyKernel
import Papers.WP.Proof.Local.TwoRootKernelUpper.Physical
import Papers.WP.Proof.Local.GlobalPatternAllocation.Descriptors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.FullPairPhysical
open WP.External WP.Critical WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.SourceUnbox
open WP.V5.CutEdgeReindex WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.TwoCarrierExactWP WP.V5.Stage1.JointPositiveKernel

/-- Pure physical edge names do not change the original connected graph. -/
theorem edge_pullback_connected_iff {n r s:ℕ}(D:MulticurveCutData n r)(e:Fin s≃Fin r):
    (edgePullback D e).ConnectedWithin Finset.univ↔D.ConnectedWithin Finset.univ:=by
  constructor
  · intro hc
    refine ⟨hc.1,?_⟩
    intro a ha b hb
    apply Relation.ReflTransGen.mono ?_ a b (hc.2 a ha b hb)
    intro u v h
    obtain ⟨hu,hv,i,h|h⟩:=h
    · exact ⟨hu,hv,e i,Or.inl h⟩
    · exact ⟨hu,hv,e i,Or.inr h⟩
  · exact WP.V5.GlobalAllocation.edge_pullback_connected D e

/-- The genuine b=0 descriptor is the SAME pure edge pullback, not an
independently constructed two-root surface or an equality data field. -/
theorem empty_cut_edgePullback {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(h0 h1:ℕ)(cs:Fin n→Fin 2):
    @emptyNominalCut n r k1 k2 p he e h0 h1 cs=
      edgePullback (@emptyNominalCut n (Fintype.card (EmptyPair p)) k1 k2 p he (Equiv.refl _) h0 h1 cs) e:=by
  rfl

/-- The true empty-complement admissible kernel follows ONE physical
edge permutation, retaining all genera, cusp labels and zero branches. -/
theorem empty_kernel_physical_reindex {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (F:FibreFamily G){n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(h0 h1:ℕ)(cs:Fin n→Fin 2)
    (g M:ℕ)(x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x R S hR hS j k hj hk f q=
      emptyAdmissiblePositiveKernel F p he h0 h1 cs (Equiv.refl _) g M (positiveLengthEquiv e.symm x)
        R S hR hS j k hj hk f q:=by
  let E:=@emptyNominalCut n r k1 k2 p he e h0 h1 cs
  let C:=@emptyNominalCut n (Fintype.card (EmptyPair p)) k1 k2 p he (Equiv.refl _) h0 h1 cs
  have hEC:E=edgePullback C e:=empty_cut_edgePullback p he e h0 h1 cs
  have hcard:r=Fintype.card (EmptyPair p):=by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hbc (v:Fin 2):E.boundaryCount v=C.boundaryCount v:=by
    change (edgePullback C e).boundaryCount v=C.boundaryCount v
    exact complete_boundary_count C e v
  have hgen (v:Fin 2):E.genus v=C.genus v:=rfl
  have hConn:E.ConnectedWithin Finset.univ↔C.ConnectedWithin Finset.univ:=by
    rw [hEC]
    exact edge_pullback_connected_iff C e
  have had:
      (CutAdmissible (g:=g) E ∧ (∀v:Fin 2,2*E.genus v+E.boundaryCount v≤M+2)) ↔
      (CutAdmissible (g:=g) C ∧ (∀v:Fin 2,2*C.genus v+C.boundaryCount v≤M+2)):=by
    change (((∀v:Fin 2,WP.Stable (E.genus v) (E.boundaryCount v)) ∧ E.ConnectedWithin Finset.univ ∧
      (∑v:Fin 2,E.genus v)+r+1=g+2) ∧ (∀v:Fin 2,2*E.genus v+E.boundaryCount v≤M+2)) ↔
      (((∀v:Fin 2,WP.Stable (C.genus v) (C.boundaryCount v)) ∧ C.ConnectedWithin Finset.univ ∧
      (∑v:Fin 2,C.genus v)+Fintype.card (EmptyPair p)+1=g+2) ∧ (∀v:Fin 2,2*C.genus v+C.boundaryCount v≤M+2))
    simp only [hcard,hbc,hgen,hConn]
  by_cases hh:CutAdmissible (g:=g) E ∧ (∀v:Fin 2,2*E.genus v+E.boundaryCount v≤M+2)
  · have hc:=had.mp hh
    dsimp only [E] at hh
    dsimp only [C] at hc
    simp only [emptyAdmissiblePositiveKernel,ite_eq_left hh,ite_eq_left hc,positive_length_inverse_identity]
  · have hc:=mt had.mpr hh
    dsimp only [E] at hh
    dsimp only [C] at hc
    simp only [emptyAdmissiblePositiveKernel,ite_eq_right hh,ite_eq_right hc]

end WP.V5.Stage1.FullPairPhysical
