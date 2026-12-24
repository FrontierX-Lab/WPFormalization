import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Aggregate
import Papers.WP.Proof.Spectral.Huang.ActualPairLeading.AttachmentProduct

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
/-! The printed two-root coefficient equals the complete planar Huang product. -/

namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

private theorem huang_candidateGeometry_nonneg {k1 k2 : ℕ}
    (x : LeadingIndex k1 k2) (d : Fin (Fintype.card (Vertex x.1.val)+1) → ℕ)
    (a0 a1 : ℕ) (hd0 : d (selectedRoots x.1.val 0) = a0)
    (hd1 : d (selectedRoots x.1.val 1) = a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0 < lam) (y : PositiveLengths (Fintype.card x.1.val.Edge)) :
    0 ≤ candidateGeometry P G x d lam y := by
  have hCoeff : 0 < (((k1.factorial : ℝ) * (k2.factorial : ℝ))⁻¹) := by positivity
  apply nonneg_of_mul_nonneg_right _ hCoeff
  rw [actual_candidate_geometric_rebase x d a0 a1 hd0 hd1 st0 st1 lam hlam y]
  have h0 : 0 ≤ wpVolume G 0 (a0+k1)
      (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val) /
        (2 * Real.pi^2)^WP.dimension 0 (a0+k1) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  have h1 : 0 ≤ wpVolume G 0 (a1+k2)
      (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val) /
        (2 * Real.pi^2)^WP.dimension 0 (a1+k2) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  exact mul_nonneg
    (mul_nonneg (mul_nonneg h0 h1) (attachmentCoefficient_nonneg lam hlam _ _ _))
    (attachmentCoefficient_nonneg lam hlam _ _ _)

private theorem actual_model_density_eq_candidates {k1 k2:ℕ}
 (p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})
 (a0 a1:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T:ℝ)(y:PositiveLengths (Fintype.card p.val.Edge)):
 actualModelDensity M p a0 a1 st0 st1 lam f T y=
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
 have hn (v : Fin (Fintype.card (Vertex p.val)+1)) (hv : v∈cs) : 0≤cand v := by
  let x : LeadingIndex k1 k2 := ⟨p,⟨v,hv⟩⟩
  exact huang_candidateGeometry_nonneg x (selectedCuspArray x a0 a1) a0 a1
    (selectedCuspArray_zero x a0 a1) (selectedCuspArray_one x a0 a1) st0 st1 lam hlam y
 change _*ENNReal.ofReal (∑v∈cs,cand v)*_ = _
 rw [ENNReal.ofReal_sum_of_nonneg hn]
 have hs:(∑v∈cs,ENNReal.ofReal (cand v))=
  ∑v:cs,ENNReal.ofReal (cand v.val):=by
  exact (Finset.sum_coe_sort cs (fun v=>ENNReal.ofReal (cand v))).symm
 rw [hs,Finset.mul_sum,Finset.sum_mul]
 rfl

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- The complete actual planar two-root model is the exhaustive weighted
leading sum, with a contribution for each of its original attachments. -/
theorem actual_model_type_eq_leading (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(W:ℝ):
 actualModelType M a0 k1 a1 k2 st0 st1 lam f T W=
 actualLeadingType M a0 k1 a1 k2 st0 st1 lam f T W:=by
 unfold actualModelType actualLeadingType
 congr 1
 rw [Fintype.sum_sigma]
 apply Finset.sum_congr rfl
 intro p _
 calc
  _=∫⁻y:PositiveLengths (Fintype.card p.val.Edge),
   ∑v:{v:Fin (Fintype.card (Vertex p.val)+1)//v∈leadingCandidates
    (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)},
    ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
    ENNReal.ofReal (rawFibre M a0 k1 st0 (firstSourceLengths p.val y).val f T/
     wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p.val y).val))*
    ENNReal.ofReal (rawFibre M a1 k2 st1 (secondSourceLengths p.val y).val f T/
     wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p.val y).val))*
    ENNReal.ofReal (candidateGeometry P G (⟨p,v⟩:LeadingIndex k1 k2)
     (selectedCuspArray ⟨p,v⟩ a0 a1) lam y)*∏e,ENNReal.ofReal (y.val e)
    ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W):=
   lintegral_congr (fun y=>actual_model_density_eq_candidates M p a0 a1 st0 st1 lam hlam f T y)
  _=_:=by
   rw [lintegral_finsetSum Finset.univ (fun v _=>
    measurable_actual_candidate_density M W0 Slices N ⟨p,v⟩ a0 a1 st0 st1 hk0 hk1 lam hlam f T B hf)]
   rfl

include W0 Slices N in
/-- Finite compact-density coefficient limit on the actual planar carriers. -/
theorem planar_profile_limit_eq_printed_product (a0 k1 a1 k2 : ℕ)
    (st0 : Stable 0 (a0+k1)) (st1 : Stable 0 (a1+k2)) (hk0 : 1≤k1) (hk1 : 1≤k2)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀t,0≤f t) :
    ENNReal.ofReal (planarProfileLimit M a0 k1 a1 k2 st0 st1 lam f T) =
      ENNReal.ofReal (typeFunctional M a0 k1 st0 lam f T) *
      ENNReal.ofReal (typeFunctional M a1 k2 st1 lam f T) := by
  rw [planar_profile_limit_ofReal M W0 Slices N a0 k1 a1 k2 st0 st1 hk0 hk1
    gs ns hg lam hlam hd f T B hf hpos,
    actual_model_type_eq_leading M W0 Slices N a0 k1 a1 k2 st0 st1 hk0 hk1
      lam hlam f T B hf (2*T)]
  exact actual_leading_type_eq_printed_product M W0 Slices N a0 k1 a1 k2 st0 st1 hk0 hk1
    lam hlam f T B hf hpos

end WP.V5.OrbitalS2
