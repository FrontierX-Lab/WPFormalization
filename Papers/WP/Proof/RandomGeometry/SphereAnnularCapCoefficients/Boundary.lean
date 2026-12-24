import Papers.WP.Proof.RandomGeometry.SphereOneEdgeCatalogue.Pairing
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsStarVolume
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Definitions

/-! Actual physical one-cuff sphere volumes, with their complete original
boundary catalogue, equal the original one-boundary EGF coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
universe u v
namespace WP.V5.Stage1.SphereAnnular
open Set WP.External WP.RandomGeometry WP.V5.Stage1.SphereEdge
open WP.Task2.CoefficientsWindows WP.V5.Stage1.BoundaryGraph
variable {n:ℕ}

def capSideEquiv (S:Finset (Fin n))(c:Fin 2):
    {p:Fin 1×Fin 2//(capCut S).edgeVertex p=c}≃Fin 1 where
  toFun p:=p.val.1
  invFun i:=⟨(i,c),rfl⟩
  left_inv p:=by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact p.property.symm
  right_inv i:=rfl

/-- Positive cuff FIRST and all original cusps after it, matching the
original boundaryCoefficient convention rather than a fresh enumeration. -/
def capBoundaryEquiv (S:Finset (Fin n))(c:Fin 2):
    (capCut S).Boundary c≃
      Fin (1+Fintype.card {i:Fin n//(capCut S).cuspVertex i=c}):=by
  change ({i:Fin n//(capCut S).cuspVertex i=c} ⊕
    {p:Fin 1×Fin 2//(capCut S).edgeVertex p=c})≃_
  exact (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (capSideEquiv S c) (Fintype.equivFin _)).trans finSumFinEquiv)

def capBoundaryIndexEquiv (S:Finset (Fin n))(c:Fin 2):
    Fin (1+Fintype.card {i:Fin n//(capCut S).cuspVertex i=c})≃
      Fin ((capCut S).boundaryCount c):=by
  letI : Fintype ((capCut S).Boundary c):=MulticurveCutData.instFintypeBoundary (capCut S) c
  exact (capBoundaryEquiv S c).symm.trans (Fintype.equivFin _)

/-- Complete physical coordinate identity; the one positive cuff is the
original x0, and every actual original cusp is assigned zero length. -/
theorem cap_boundary_lengths (S:Finset (Fin n))(c:Fin 2)(x:Fin 1→ℝ):
    (capCut S).boundaryLengths x c ∘capBoundaryIndexEquiv S c=
      extendBoundaryLengths (1+Fintype.card {i:Fin n//(capCut S).cuspVertex i=c}) x:=by
  let _ : Fintype ((capCut S).Boundary c):=MulticurveCutData.instFintypeBoundary (capCut S) c
  funext i
  let eB : (capCut S).Boundary c≃Fin ((capCut S).boundaryCount c):=Fintype.equivFin _
  have he:=eB.symm_apply_apply ((capBoundaryEquiv S c).symm i)
  have hm:=congrArg
    (Sum.elim (fun _=>(0:ℝ)) (fun e=>x e.val.1):(capCut S).Boundary c→ℝ) he
  have ht:=pants_boundaryLengths_eq_sumElim (capCut S) x c (capBoundaryIndexEquiv S c i)
  change _=_
  refine ht.trans (hm.trans ?_)
  change Sum.elim (fun _=>(0:ℝ)) (fun e=>x e.val.1) ((capBoundaryEquiv S c).symm i)=
    (if h:i.val<1 then x ⟨i.val,h⟩ else 0)
  obtain ⟨p,rfl⟩:=finSumFinEquiv.surjective i
  cases p with
  | inl e =>
    have he0:e=0:=Subsingleton.elim _ _
    subst e
    simp [capBoundaryEquiv,capSideEquiv]
    rfl
  | inr q =>
    simp [capBoundaryEquiv,capSideEquiv]
    rfl

variable {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)

/-- Actual stable one-cuff volume equals its original EGF coefficient
with exactly the original P-power and cusp factorial. -/
theorem cap_volume_coefficient (S:StableCaps n)(c:Fin 2)(x:Fin 1→ℝ)(hx:∀i,0≤x i):
    wpVolume G 0 ((capCut S.val).boundaryCount c) ((capCut S.val).boundaryLengths x c)=
      ((2*Real.pi^2)^WP.dimension 0 (1+Fintype.card {i:Fin n//(capCut S.val).cuspVertex i=c})*
        (Fintype.card {i:Fin n//(capCut S.val).cuspVertex i=c}).factorial)*
      boundaryCoefficient P G 0 1 x (Fintype.card {i:Fin n//(capCut S.val).cuspVertex i=c}):=by
  let m:=Fintype.card {i:Fin n//(capCut S.val).cuspVertex i=c}
  have hcap:=capCut_stable S.val S.property.1 S.property.2 c
  have hcount:(capCut S.val).boundaryCount c=m+1:=
    one_edge_boundaryCount _ (capCut_connected _) rfl c
  have hs:WP.Stable 0 (1+m):=by
    change WP.Stable 0 ((capCut S.val).boundaryCount c) at hcap
    rw [hcount] at hcap
    simpa only [Nat.add_comm] using hcap
  have hnormal:=WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 _ _ hcap
    ((capCut S.val).boundaryLengths_nonneg x hx c)
  have hvol:wpVolume G 0 ((capCut S.val).boundaryCount c) ((capCut S.val).boundaryLengths x c)=
      wpVolume G 0 (1+m) (extendBoundaryLengths (1+m) x):=by
    rw [hnormal,WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (1+m) _ hs]
    · have he:=boundaryVolumeModel_reindex P 0 (1+m) ((capCut S.val).boundaryCount c)
        ((capCut S.val).boundaryLengths x c) (capBoundaryIndexEquiv S.val c)
      rw [cap_boundary_lengths] at he
      exact he.symm
    · intro i
      change 0≤(if h:i.val<1 then x ⟨i.val,h⟩ else 0)
      split_ifs
      · exact hx _
      · exact le_refl 0
  change _=((2*Real.pi^2)^WP.dimension 0 (1+m)*(m.factorial:ℝ))*boundaryCoefficient P G 0 1 x m
  rw [hvol]
  change wpVolume G 0 (1+m) (extendBoundaryLengths (1+m) x)=
    ((2*Real.pi^2)^WP.dimension 0 (1+m)*(m.factorial:ℝ))*
      (if WP.Stable 0 (1+m) then
        wpVolume G 0 (1+m) (extendBoundaryLengths (1+m) x)/
          ((2*Real.pi^2)^WP.dimension 0 (1+m)*(m.factorial:ℝ)) else 0)
  rw [ite_eq_left hs]
  have hden:((2*Real.pi^2)^WP.dimension 0 (1+m)*(m.factorial:ℝ))≠0:=by positivity
  exact (mul_div_cancel₀ _ hden).symm

end WP.V5.Stage1.SphereAnnular
