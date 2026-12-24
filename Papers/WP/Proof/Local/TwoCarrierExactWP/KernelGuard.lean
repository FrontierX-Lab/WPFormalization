import Papers.WP.Proof.Local.TwoCarrierExactWP.Pooled
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Admissible

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.TwoCarrierExactWP
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.PooledPair WP.V5.Stage1.JointMatching WP.V5.Stage1.JointPositiveKernel
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.Local.Representation

/-- An original exterior block genuinely supplies the third vertex. -/
theorem slot_vertices_ge_three {k:ℕ}(p:SlotPattern k):3≤Fintype.card (Vertex p)+1 := by
  have hb:Nonempty (Block p):=by
    obtain ⟨b,hb⟩:=p.hasExterior
    exact ⟨⟨b,hb⟩⟩
  have hpos:=Fintype.card_pos_iff.mpr hb
  simp only [Vertex,Fintype.card_sum,Fintype.card_unit]
  omega

/-- A nonzero explicit kernel already enforces all actual catalogue
admissibility conditions. No realization assumption is added. -/
theorem kernel_forces_admissible {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (F:FibreFamily G){g n r k1 k2:ℕ}(M:ℕ)(p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card p.Edge))(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)
    (hnz:admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q≠0):
    CutAdmissible (g:=g) ((twoRootSkeleton p e).cutData a.1 a.2) := by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  have hAd:((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1))∧
      (∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2)∧
      (twoRootSkeleton p e).Connected:=by
    by_contra h
    dsimp only [E] at h
    exact hnz (by simp only [admissiblePositiveKernel,ite_eq_right h])
  have hK:independentPositiveKernel F p a e x R S hR hS j k hj hk f q≠0:=by
    have hAd':=hAd
    dsimp only [E] at hAd'
    simpa only [admissiblePositiveKernel,ite_eq_left hAd'] using hnz
  have hst:∀v,WP.Stable (E.genus v) (E.boundaryCount v):=by
    by_contra h
    dsimp only [E] at h
    exact hK (by simp only [independentPositiveKernel,dite_eq_right h])
  refine ⟨hst,?_,hAd.1⟩
  exact hAd.2.2

/-- The genuine nonrealizable branch is zero in the original explicit
kernel, so the exact catalogue indicator may be removed by proof. -/
theorem kernel_admissibility_guard {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (F:FibreFamily G){g n r k1 k2:ℕ}(M:ℕ)(p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card p.Edge))(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (if CutAdmissible (g:=g) ((twoRootSkeleton p e).cutData a.1 a.2)
      then admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)=
    admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q := by
  by_cases h:admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q=0
  · simp only [h,ite_self]
  · rw [ite_eq_left (kernel_forces_admissible F M p a e x R S hR hS j k hj hk f q h)]

/-- EXACT actual catalogue enumeration of every explicit joint allocation
kernel, including all genus/cusp arrays and the original physical edge order. -/
theorem actual_pooled_kernel_exact {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    (F:FibreFamily G){g n r k1 k2:ℕ}(M:ℕ)(p:SlotPattern (k1+k2))(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:NormalMatching (T.cut o) (rho 0) (rho 1) p,
          admissiblePositiveKernel F g M p
            (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).1
            (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).2.1
            x R S hR hS j k hj hk f q))=
    ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      ∑'e:Fin r≃Fin (Fintype.card p.Edge),admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q := by
  have h:=actual_pooled_catalogue_exact (g:=g) (n:=n) T p (slot_vertices_ge_three p)
    (fun a e=>admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q)
  simpa only [kernel_admissibility_guard] using h

end WP.V5.Stage1.TwoCarrierExactWP
