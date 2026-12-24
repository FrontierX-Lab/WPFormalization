import Papers.WP.Proof.Local.TwoRootIndependentKernel.Admissible
import Papers.WP.Proof.Local.TwoRootKernelUpper.Ranks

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
namespace WP.V5.Stage1.PairKernelUpper
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.GenuineChildCut
open WP.V5.CutEdgeReindex WP.V5.RawFibre WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairEdges WP.V5.Stage1.JointPositiveKernel WP.Critical
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- Full original Euler/caps/connectivity survive the physical edge
change, including the zero branches of the actual admissible kernel. -/
theorem admissible_kernel_physical_reindex (F : FibreFamily G)
    (g M : ℕ) {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q=
      admissiblePositiveKernel F g M p a (Equiv.refl _) (positiveLengthEquiv e.symm x)
        R S hR hS j k hj hk f q:=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  let C:=(twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2
  have hEC : E=edgePullback C e:=twoRoot_cutData_edgePullback p e a.1 a.2
  have hcard : r=Fintype.card (SlotPattern.Edge p):=by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hbc (v) : E.boundaryCount v=C.boundaryCount v:=by
    change (edgePullback C e).boundaryCount v=C.boundaryCount v
    exact complete_boundary_count C e v
  have hpull {n0 r0 s0 : ℕ} (D : MulticurveCutData n0 r0) (e0 : Fin s0≃Fin r0)
      (hc : D.ConnectedWithin Finset.univ) :
      (edgePullback D e0).ConnectedWithin Finset.univ:=by
    refine ⟨hc.1,?_⟩
    intro b hb c hc'
    apply Relation.ReflTransGen.mono ?_ b c (hc.2 b hb c hc')
    intro u v h
    obtain ⟨hu,hv,i,h|h⟩:=h
    · refine ⟨hu,hv,e0.symm i,Or.inl ?_⟩
      simpa only [edgePullback,Equiv.apply_symm_apply] using h
    · refine ⟨hu,hv,e0.symm i,Or.inr ?_⟩
      simpa only [edgePullback,Equiv.apply_symm_apply] using h
  have hConn : (twoRootSkeleton p e).Connected↔(twoRootSkeleton p (Equiv.refl _)).Connected:=by
    change E.ConnectedWithin Finset.univ↔C.ConnectedWithin Finset.univ
    constructor
    · intro hc
      refine ⟨hc.1,?_⟩
      intro b hb c hc'
      apply Relation.ReflTransGen.mono ?_ b c (hc.2 b hb c hc')
      intro u v h
      obtain ⟨hu,hv,i,h|h⟩:=h
      · exact ⟨hu,hv,e i,Or.inl h⟩
      · exact ⟨hu,hv,e i,Or.inr h⟩
    · intro hc
      rw [hEC]
      exact hpull C e hc
  have had : (((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i : Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2) ∧
      (twoRootSkeleton p e).Connected) ↔
      (((∑v,a.1 v)+Fintype.card (SlotPattern.Edge p)+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i : Fin 2,2*a.1 (selectedRoots p i)+C.boundaryCount (selectedRoots p i)≤M+2) ∧
      (twoRootSkeleton p (Equiv.refl _)).Connected):=by
    simp only [hcard,hbc,hConn]
  dsimp only [E,C] at had
  by_cases h : ((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i : Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2) ∧
      (twoRootSkeleton p e).Connected
  · have hh:=had.mp h
    dsimp only [E] at h
    simp only [admissiblePositiveKernel,ite_eq_left h,ite_eq_left hh]
    exact independent_kernel_physical_reindex F p a e x R S hR hS j k hj hk f q
  · have hh:=mt had.mpr h
    dsimp only [E] at h
    simp only [admissiblePositiveKernel,ite_eq_right h,ite_eq_right hh]

/-- The original r! and ALL actual edge counts cancel exactly once for
one joint pattern/allocation. No multiple-rank upper estimate is substituted. -/
theorem admissible_kernel_edge_rank_sum (F : FibreFamily G)
    (g M B : ℕ) {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (W R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
      (∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
        ∫⁻x : PositiveLengths r,admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q*
          ∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox r W)))=
      if Fintype.card (SlotPattern.Edge p)≤B then
        (∫⁻y : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
          admissiblePositiveKernel F g M p a (Equiv.refl _) y R S hR hS j k hj hk f q*
            ∏i,ENNReal.ofReal (y.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)) else 0:=by
  calc
    _=(∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
        (∑e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
          ∫⁻x : PositiveLengths r,
            admissiblePositiveKernel F g M p a (Equiv.refl _) (positiveLengthEquiv e.symm x)
              R S hR hS j k hj hk f q * ∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox r W))):=by
      apply Finset.sum_congr rfl
      intro r _hr
      congr 1
      apply Finset.sum_congr rfl
      intro e _he
      apply lintegral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun v : ℝ≥0∞=>v*∏i,ENNReal.ofReal (x.val i))
        (admissible_kernel_physical_reindex F g M p a e x R S hR hS j k hj hk f q)
    _=_:=physical_edge_rank_sum B (Fintype.card (SlotPattern.Edge p)) W
      (fun y=>admissiblePositiveKernel F g M p a (Equiv.refl _) y R S hR hS j k hj hk f q)

end WP.V5.Stage1.PairKernelUpper
