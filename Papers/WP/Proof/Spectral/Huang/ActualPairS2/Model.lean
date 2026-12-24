import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Sides

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

private theorem ofReal_sum_le_sum {alpha:Type*}(s:Finset alpha)(f:alpha→ℝ):
 ENNReal.ofReal (∑i∈s,f i)≤∑i∈s,ENNReal.ofReal (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
  rw [Finset.sum_insert ha,Finset.sum_insert ha]
  exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

theorem actual_average_raw_ratio {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))
 (L:PositiveLengths k)(f:ℝ→ℝ)(T:ℝ):
 huangCarrierFibre G M 0 a k st L.val f T=
 rawFibre M a k st L.val f T/wpVolume G 0 (a+k) (carrierBoundaryLengths a L.val):=by
 unfold huangCarrierFibre rawFibre
 simp only [dite_eq_left L.property]

/-- The literal full c2 model in the original two independent source root
vectors. Each ratio is clipped separately for arbitrary signed tests. -/
def actualModelDensity {k1 k2:ℕ}(p:{p:SlotPattern (k1+k2)//
 (twoRootSkeleton p (Equiv.refl _)).Connected})
 (a0 a1:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (lam:ℝ)(f:ℝ→ℝ)(T:ℝ)(y:PositiveLengths (Fintype.card p.val.Edge)):ℝ≥0∞:=
 ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
 ENNReal.ofReal (huangCarrierFibre G M 0 a0 k1 st0 (firstSourceLengths p.val y).val f T)*
 ENNReal.ofReal (huangCarrierFibre G M 0 a1 k2 st1 (secondSourceLengths p.val y).val f T)*
 ENNReal.ofReal (fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
  (fun _=>0) (fun i=>if i=selectedRoots p.val 0 then a0 else
    if i=selectedRoots p.val 1 then a1 else 0) lam y.val)*∏e,ENNReal.ofReal (y.val e)

theorem actual_model_density_le_candidates {k1 k2:ℕ}
 (p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})
 (a0 a1:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (lam:ℝ)(f:ℝ→ℝ)(T:ℝ)(y:PositiveLengths (Fintype.card p.val.Edge)):
 actualModelDensity M p a0 a1 st0 st1 lam f T y≤
 ∑v:{v:Fin (Fintype.card (Vertex p.val)+1)//v∈leadingCandidates
  (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)},
 ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
 ENNReal.ofReal (rawFibre M a0 k1 st0 (firstSourceLengths p.val y).val f T/
  wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p.val y).val))*
 ENNReal.ofReal (rawFibre M a1 k2 st1 (secondSourceLengths p.val y).val f T/
  wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p.val y).val))*
 ENNReal.ofReal (candidateGeometry P G (⟨p,v⟩:LeadingIndex k1 k2)
  (selectedCuspArray ⟨p,v⟩ a0 a1) lam y)*∏e,ENNReal.ofReal (y.val e):=by
 unfold actualModelDensity
 rw [actual_average_raw_ratio,actual_average_raw_ratio]
 let cs:=leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)
 let cand:Fin (Fintype.card (Vertex p.val)+1)→ℝ:=fun v=>
  fixedAmplitude P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
   (fun _=>0) (fun i=>if i=selectedRoots p.val 0 then a0 else
    if i=selectedRoots p.val 1 then a1 else 0) v lam y.val*
  WP.V5.Stage1.ActualBoundaryGraph.capProductValue P G
   (WP.V5.Stage1.LeadingCompact.capVertices (roots p.val) v).card
   (WP.V5.Stage1.LeadingCompact.capDegrees (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) v)
   (WP.V5.Stage1.LeadingCompact.capLengths (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) v y.val)
   (XR (densityY lam))
 change _*ENNReal.ofReal (∑v∈cs,cand v)*_≤ _
 have he:=ofReal_sum_le_sum cs cand
 have hs:(∑v∈cs,ENNReal.ofReal (cand v))=
  ∑v:cs,ENNReal.ofReal (cand v.val):=by
  exact (Finset.sum_coe_sort cs (fun v=>ENNReal.ofReal (cand v))).symm
 calc
  _≤_*((∑v∈cs,ENNReal.ofReal (cand v)))*_:=by
   exact mul_le_mul (mul_le_mul le_rfl he bot_le bot_le) le_rfl bot_le bot_le
  _=_:=by
   rw [hs,Finset.mul_sum,Finset.sum_mul]
   rfl

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Exact actual WP value dictionary to the two physical sideLab roots.
This is not a scalar-volume argument or an assumption on their values. -/
theorem actual_model_density_eq_physical_root_values {k1 k2:ℕ}
 (p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})
 (a0 a1:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (stp0:Stable 0 (a0+(twoRootSkeleton p.val (Equiv.refl _)).degree (selectedRoots p.val 0)))
 (stp1:Stable 0 (a1+(twoRootSkeleton p.val (Equiv.refl _)).degree (selectedRoots p.val 1)))
 (lam:ℝ)(f:ℝ→ℝ)(T:ℝ)(y:PositiveLengths (Fintype.card p.val.Edge)):
 actualModelDensity M p a0 a1 st0 st1 lam f T y=
 ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
 ENNReal.ofReal (huangCarrierFibre G M 0 a0
  ((twoRootSkeleton p.val (Equiv.refl _)).degree (selectedRoots p.val 0)) stp0
  (physicalLengths (twoRootSkeleton p.val (Equiv.refl _)) y.val (selectedRoots p.val 0)) f T)*
 ENNReal.ofReal (huangCarrierFibre G M 0 a1
  ((twoRootSkeleton p.val (Equiv.refl _)).degree (selectedRoots p.val 1)) stp1
  (physicalLengths (twoRootSkeleton p.val (Equiv.refl _)) y.val (selectedRoots p.val 1)) f T)*
 ENNReal.ofReal (fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
  (fun _=>0) (fun i=>if i=selectedRoots p.val 0 then a0 else
    if i=selectedRoots p.val 1 then a1 else 0) lam y.val)*∏e,ENNReal.ofReal (y.val e):=by
 unfold actualModelDensity
 rw [actual_first_root_average W0 Slices M N p.val a0 stp0 st0 y f T,
  actual_second_root_average W0 Slices M N p.val a1 stp1 st1 y f T]

end WP.V5.OrbitalS2
