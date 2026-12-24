import Papers.WP.Proof.Local.TwoRootIndependentKernel.Kernel

/-! The actual independent source kernel uses one canonical physical
vector after the true edge change. No root measure or cusp label changes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.JointPositiveKernel
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.GenuineChildCut
open WP.V5.CutEdgeReindex WP.V5.RawFibre WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairEdges
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- True finite actual measure masses under the SAME boundary-volume
reindexing, without normalizing them to probability measures. -/
theorem edgePullback_component_mass {n r s : ℕ} (D : MulticurveCutData n s)
    (e : Fin r≃Fin s) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (y : Fin s→ℝ) (hy : ∀i,0≤y i) (c : Fin D.components) :
    G.wpMeasure ((edgePullback D e).genus c) ((edgePullback D e).boundaryCount c)
      ((edgePullback D e).boundaryLengths (y∘e) c) univ=
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths y c) univ:=by
  calc
    _=ENNReal.ofReal (wpVolume G ((edgePullback D e).genus c)
        ((edgePullback D e).boundaryCount c) ((edgePullback D e).boundaryLengths (y∘e) c)):=
      (ENNReal.ofReal_toReal (G.finite_volume _ _ _ (edgePullback_stable D e st c)
        ((edgePullback D e).boundaryLengths_nonneg (y∘e) (fun i=>hy (e i)) c))).symm
    _=ENNReal.ofReal (wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths y c)):=
      congrArg ENNReal.ofReal (edgePullback_component_volume G D e st y hy c)
    _=_:=ENNReal.ofReal_toReal (G.finite_volume _ _ _ (st c) (D.boundaryLengths_nonneg y hy c))

/-- The existing positive physical coordinate equivalence is literal at
the identity permutation; no new measure or coordinate object is declared. -/
theorem positive_length_identity (s : ℕ) (y : PositiveLengths s) :
    positiveLengthEquiv (Equiv.refl (Fin s)) y=y:=by
  apply Subtype.ext
  rfl

theorem positive_length_inverse_identity (s : ℕ) (y : PositiveLengths s) :
    positiveLengthEquiv (Equiv.refl (Fin s)).symm y=y:=by
  apply Subtype.ext
  rfl

/-- The whole ACTUAL source kernel follows one physical edge change,
including both root I_f, all outside WP masses and invalid allocations. -/
theorem independent_kernel_physical_reindex (F : FibreFamily G)
    {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    independentPositiveKernel F p a e x R S hR hS j k hj hk f q=
      independentPositiveKernel F p a (Equiv.refl _) (positiveLengthEquiv e.symm x)
        R S hR hS j k hj hk f q:=by
  let C:=(twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  let y:=positiveLengthEquiv e.symm x
  have hEC : E=edgePullback C e:=twoRoot_cutData_edgePullback p e a.1 a.2
  have hxy : y.val∘e=x.val:=by
    funext i
    exact congrArg x.val (e.symm_apply_apply i)
  by_cases hC : ∀v,WP.Stable (C.genus v) (C.boundaryCount v)
  · have hE : ∀v,WP.Stable (E.genus v) (E.boundaryCount v):=by
      rw [hEC]
      exact edgePullback_stable C e hC
    have hm : (∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),
        G.wpMeasure (E.genus v) (E.boundaryCount v) (E.boundaryLengths x.val v) univ)=
        ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),
          G.wpMeasure (C.genus v) (C.boundaryCount v) (C.boundaryLengths y.val v) univ:=by
      apply Finset.prod_congr rfl
      intro v _hv
      change G.wpMeasure ((edgePullback C e).genus v) ((edgePullback C e).boundaryCount v)
        ((edgePullback C e).boundaryLengths x.val v) univ=_
      rw [←hxy]
      exact edgePullback_component_mass C e hC y.val (fun i=>(y.property i).le) v
    dsimp only [E,C] at hE hC
    simp only [independentPositiveKernel,dite_eq_left hE,dite_eq_left hC,
      positive_length_inverse_identity]
    rw [hm]
    rfl
  · have hE : ¬∀v,WP.Stable (E.genus v) (E.boundaryCount v):=by
      intro h
      apply hC
      intro v
      have hv:=h v
      change WP.Stable ((edgePullback C e).genus v) ((edgePullback C e).boundaryCount v) at hv
      rw [complete_boundary_count] at hv
      exact hv
    dsimp only [E,C] at hE hC
    simp only [independentPositiveKernel,dite_eq_right hE,dite_eq_right hC]

end WP.V5.Stage1.JointPositiveKernel
