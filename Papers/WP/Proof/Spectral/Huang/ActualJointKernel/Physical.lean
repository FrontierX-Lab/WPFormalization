import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Edges
import Papers.WP.Proof.Local.TwoRootKernelUpper.Ranks

/-! Exact common physical-coordinate change of the genuine AH kernel.
The original r! is cancelled at its unique matching edge rank. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointKernel
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.CutEdgeReindex WP.V5.Stage1.PairEdges WP.V5.Stage1.PairKernelUpper
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Every actual root average and the full physical volume follow the
SAME edge equivalence, including unstable and empty-root branches. -/
theorem independent_orbital_physical_reindex {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    independentOrbitalKernel M p a e x f q T S=
      independentOrbitalKernel M p a (Equiv.refl _) (positiveLengthEquiv e.symm x) f q T S:=by
  let D:=(twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  let y:=positiveLengthEquiv e.symm x
  have hED:E=edgePullback D e:=twoRoot_cutData_edgePullback p e a.1 a.2
  have hxy:y.val∘e=x.val:=by
    funext i
    exact congrArg x.val (e.symm_apply_apply i)
  have hpoint:positiveLengthEquiv e y=x:=Subtype.ext hxy
  by_cases st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)
  · have stE:∀c,WP.Stable (E.genus c) (E.boundaryCount c):=by
      rw [hED]
      exact edgePullback_stable D e st
    have h:=edgePullback_pair_weight W0 Slices M N D e st
      (selectedRoots p 0) (selectedRoots p 1) y f q T S B C hf hq
    change E.volumeProduct G (y.val∘e)*
      rootAverage M E stE (selectedRoots p 0) (positiveLengthEquiv e y) f T*
      rootAverage M E stE (selectedRoots p 1) (positiveLengthEquiv e y) q S=_ at h
    rw [hxy,hpoint] at h
    dsimp only [D,E] at st stE
    simp only [independentOrbitalKernel,dite_eq_left st,dite_eq_left stE]
    exact congrArg ENNReal.ofReal h
  · have stE:¬∀c,WP.Stable (E.genus c) (E.boundaryCount c):=by
      intro hs
      apply st
      intro c
      have hv:=hs c
      change WP.Stable ((edgePullback D e).genus c) ((edgePullback D e).boundaryCount c) at hv
      rw [complete_boundary_count] at hv
      exact hv
    dsimp only [D,E] at st stE
    simp only [independentOrbitalKernel,dite_eq_right st,dite_eq_right stE]

include W0 Slices N in
/-- Original Euler, caps and connectivity are unchanged by the same
actual coordinate reindexing; no root or edge is dropped. -/
theorem admissible_orbital_physical_reindex (g m:ℕ) {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    admissibleOrbitalKernel M g m p a e x f q T S=
      admissibleOrbitalKernel M g m p a (Equiv.refl _) (positiveLengthEquiv e.symm x) f q T S:=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  let D:=(twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2
  have hED:E=edgePullback D e:=twoRoot_cutData_edgePullback p e a.1 a.2
  have hcard:r=Fintype.card (SlotPattern.Edge p):=by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hbc(c):E.boundaryCount c=D.boundaryCount c:=complete_boundary_count D e c
  have hConn:(twoRootSkeleton p e).Connected↔(twoRootSkeleton p (Equiv.refl _)).Connected:=by
    change E.ConnectedWithin Finset.univ↔D.ConnectedWithin Finset.univ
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
      rw [hED]
      refine ⟨hc.1,?_⟩
      intro b hb c hc'
      apply Relation.ReflTransGen.mono ?_ b c (hc.2 b hb c hc')
      intro u v h
      obtain ⟨hu,hv,i,h|h⟩:=h
      · refine ⟨hu,hv,e.symm i,Or.inl ?_⟩
        simpa only [edgePullback,Equiv.apply_symm_apply] using h
      · refine ⟨hu,hv,e.symm i,Or.inr ?_⟩
        simpa only [edgePullback,Equiv.apply_symm_apply] using h
  have hAd:(((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧
      (twoRootSkeleton p e).Connected)↔
      (((∑v,a.1 v)+Fintype.card (SlotPattern.Edge p)+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*a.1 (selectedRoots p i)+D.boundaryCount (selectedRoots p i)≤ m+2) ∧
      (twoRootSkeleton p (Equiv.refl _)).Connected):=by
    simp only [hcard,hbc,hConn]
  dsimp only [E,D] at hAd
  by_cases h:((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧
      (twoRootSkeleton p e).Connected
  · have hh:=hAd.mp h
    dsimp only [E] at h
    simp only [admissibleOrbitalKernel,ite_eq_left h,ite_eq_left hh]
    exact independent_orbital_physical_reindex W0 Slices M N p a e x f q T S B C hf hq
  · have hh:=mt hAd.mpr h
    dsimp only [E] at h
    simp only [admissibleOrbitalKernel,ite_eq_right h,ite_eq_right hh]

include W0 Slices N in
/-- The original edge factorial cancels in exactly ONE rank term.
No pool cardinality or repeated-rank majorant replaces this identity. -/
theorem orbital_kernel_edge_rank_sum (g m b:ℕ) {n k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (W:ℝ) (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑r∈Finset.range (b+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
        ∫⁻x:PositiveLengths r,admissibleOrbitalKernel M g m p a e x f q T S*
          ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
      if Fintype.card (SlotPattern.Edge p)≤b then
        (∫⁻y:PositiveLengths (Fintype.card (SlotPattern.Edge p)),
          admissibleOrbitalKernel M g m p a (Equiv.refl _) y f q T S*
            ∏i,ENNReal.ofReal (y.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)) else 0:=by
  calc
    _=(∑r∈Finset.range (b+1),(r.factorial:ℝ≥0∞)⁻¹*
        ∑e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
          ∫⁻x:PositiveLengths r,
            admissibleOrbitalKernel M g m p a (Equiv.refl _) (positiveLengthEquiv e.symm x) f q T S*
              ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
      apply Finset.sum_congr rfl
      intro r _hr
      congr 1
      apply Finset.sum_congr rfl
      intro e _he
      apply lintegral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun v:ℝ≥0∞=>v*∏i,ENNReal.ofReal (x.val i))
        (admissible_orbital_physical_reindex W0 Slices M N g m p a e x f q T S B C hf hq)
    _=_:=physical_edge_rank_sum b (Fintype.card (SlotPattern.Edge p)) W
      (fun y=>admissibleOrbitalKernel M g m p a (Equiv.refl _) y f q T S)

end WP.V5.AHJointKernel
