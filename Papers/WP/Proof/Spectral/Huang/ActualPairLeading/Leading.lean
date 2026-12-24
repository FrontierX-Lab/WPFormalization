import Papers.WP.Proof.Spectral.Huang.ActualPairLeading.Mass
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Cutoff

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
namespace WP.V5.OrbitalLeadingPair
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof
open WP.V5.Stage1.TwoRootWeighted WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.NonsimpleFunctional WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- Only the two distinguished root cusp counts are prescribed. The
complete outside cusp/genus allocations remain in the actual kernel. -/
def selectedCuspArray {k1 k2:ℕ}(x:LeadingIndex k1 k2)(a0 a1:ℕ)
 (i:Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex x.1.val)+1)):ℕ:=
 if i=selectedRoots x.1.val 0 then a0 else if i=selectedRoots x.1.val 1 then a1 else 0

theorem selectedCuspArray_zero {k1 k2:ℕ}(x:LeadingIndex k1 k2)(a0 a1:ℕ):
 selectedCuspArray x a0 a1 (selectedRoots x.1.val 0)=a0:=by
 simp only [selectedCuspArray,ite_true]

theorem selectedCuspArray_one {k1 k2:ℕ}(x:LeadingIndex k1 k2)(a0 a1:ℕ):
 selectedCuspArray x a0 a1 (selectedRoots x.1.val 1)=a1:=by
 have hn:selectedRoots x.1.val 1≠selectedRoots x.1.val 0:=by
  intro he
  exact (by decide:(1:Fin 2)≠0) ((selectedRoots_injective x.1.val) he)
 simp only [selectedCuspArray,hn,ite_false,ite_true]

/-- The actual leading candidate sum, with its original two k! factors.
The roots are ordered, and no extra two is inserted. -/
def actualLeadingType (a0 k1 a1 k2:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (lam:ℝ)(f:ℝ→ℝ)(T W:ℝ):ℝ≥0∞:=
 ENNReal.ofReal lam^2*∑x:LeadingIndex k1 k2,
  actualCandidateIntegral P G x (selectedCuspArray x a0 a1) a0 a1 lam W
   (fun L=>rawFibre M a0 k1 st0 L.val f T)
   (fun L=>rawFibre M a1 k2 st1 L.val f T)

theorem actual_type_nonneg (a k:ℕ)(st:Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T:ℝ)(hpos:∀t,0≤f t):
 0≤typeFunctional M a k st lam f T:=by
 rw [typeFunctional_eq_source]
 apply mul_nonneg
 · exact div_nonneg (mul_nonneg hlam.le (zpow_nonneg (density_saddle_mem lam hlam).1.le _))
    (by positivity)
 · apply integral_nonneg_of_ae
   filter_upwards [ae_restrict_mem (measurableSet_positive_lengths k)] with L hL
   apply mul_nonneg
   · exact mul_nonneg (zpow_nonneg (by positivity) _)
      (actual_raw_nonneg M a k st L f T hpos)
   · apply mul_nonneg
     · apply Finset.sum_nonneg
       intro i _
       apply mul_nonneg (boundaryFactor_pos _ _).le
       apply Finset.prod_nonneg
       intro s _
       rw [←(WP.V5.CoefficientsVolume.PlanarCap.cap_real_hasSum P G (L s)
        (XR (densityY lam)) (hL s).le
         ⟨(density_saddle_mem lam hlam).1.le,(density_saddle_mem lam hlam).2⟩).tsum_eq]
       exact tsum_nonneg (fun n=>mul_nonneg
        (WP.V5.CoefficientsVolume.PlanarCap.cap_coefficient_nonneg P G (L s) n)
        (pow_nonneg (density_saddle_mem lam hlam).1.le _))
     · exact Finset.prod_nonneg (fun i _=>(hL i).le)

theorem actual_typeContribution_nonneg (q:ℕ×ℕ)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T:ℝ)(hpos:∀t,0≤f t):
 0≤typeContribution M q lam f T:=by
 unfold typeContribution
 split_ifs with hs
 · exact actual_type_nonneg M _ _ hs.1 lam hlam f T hpos
 · exact le_refl 0

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- The complete variable-weight injection is applied only for a genuinely
nonnegative test. Its two AH roots have the SAME M and the original WP law. -/
theorem actual_leading_type_le_product (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t)(W:ℝ):
 actualLeadingType M a0 k1 a1 k2 st0 st1 lam f T W≤
 ENNReal.ofReal (typeFunctional M a0 k1 st0 lam f T)*
 ENNReal.ofReal (typeFunctional M a1 k2 st1 lam f T):=by
 have he:=actual_ah_leading_integrals_le M W0 Slices N
  (fun x=>selectedCuspArray x a0 a1) a0 a1
  (fun x=>selectedCuspArray_zero x a0 a1) (fun x=>selectedCuspArray_one x a0 a1)
  st0 st1 hk0 hk1 lam hlam W f T B hf
 have h0:=actual_attachment_mass_le_type M W0 Slices N a0 st0 hk0 lam hlam f T B hf hpos W
 have h1:=actual_attachment_mass_le_type M W0 Slices N a1 st1 hk1 lam hlam f T B hf hpos W
 calc
  _≤ENNReal.ofReal lam^2*(attachmentMass M a0 st0 lam f T W*
    attachmentMass M a1 st1 lam f T W):=by
   unfold actualLeadingType
   exact mul_le_mul le_rfl he bot_le bot_le
  _=(ENNReal.ofReal lam*attachmentMass M a0 st0 lam f T W)*
    (ENNReal.ofReal lam*attachmentMass M a1 st1 lam f T W):=by rw [pow_two];ac_rfl
  _≤_:=mul_le_mul h0 h1 bot_le bot_le

def actualLeadingContribution (q0 q1:ℕ×ℕ)(lam:ℝ)(f:ℝ→ℝ)(T W:ℝ):ℝ≥0∞:=
 if h0:Stable 0 (q0.1+q0.2)∧1≤q0.2 then
  if h1:Stable 0 (q1.1+q1.2)∧1≤q1.2 then
   actualLeadingType M q0.1 q0.2 q1.1 q1.2 h0.1 h1.1 lam f T W
  else 0
 else 0

include W0 Slices N in
theorem actual_leading_contribution_le (q0 q1:ℕ×ℕ)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t)(W:ℝ):
 actualLeadingContribution M q0 q1 lam f T W≤
 ENNReal.ofReal (typeContribution M q0 lam f T)*
 ENNReal.ofReal (typeContribution M q1 lam f T):=by
 unfold actualLeadingContribution typeContribution
 split_ifs with h0 h1
 · exact actual_leading_type_le_product M W0 Slices N _ _ _ _ h0.1 h1.1 h0.2 h1.2
    lam hlam f T B hf hpos W
 · exact bot_le
 · exact bot_le
 · exact bot_le

include W0 Slices N in
/-- Finite type assembly of the literal AH leading integrals. The result
is the SAME original Ω_ns squared; both source factorials, physical edge
Jacobian, and ordered-root multiplicity are retained. -/
theorem actual_finite_leading_sum_le_omega_sq
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t)(W:ℝ):
 (∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
   actualLeadingContribution M q0 q1 lam f T W)≤
 ENNReal.ofReal (nonsimpleFunctional M lam f T)^2:=by
 have hsum:(∑q∈finiteTypeSet T,ENNReal.ofReal (typeContribution M q lam f T))=
  ENNReal.ofReal (nonsimpleFunctional M lam f T):=by
  rw [nonsimpleFunctional_eq_finite M
   (Classical.intrinsic_fibre_source W0 Slices M N) f T B hf lam,
   ENNReal.ofReal_sum_of_nonneg (fun q _=>actual_typeContribution_nonneg M q lam hlam f T hpos)]
 calc
  _≤∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
    ENNReal.ofReal (typeContribution M q0 lam f T)*
    ENNReal.ofReal (typeContribution M q1 lam f T):=by
   apply Finset.sum_le_sum
   intro q0 _
   apply Finset.sum_le_sum
   intro q1 _
   exact actual_leading_contribution_le M W0 Slices N q0 q1 lam hlam f T B hf hpos W
  _=(∑q∈finiteTypeSet T,ENNReal.ofReal (typeContribution M q lam f T))^2:=by
   rw [pow_two,Finset.sum_mul_sum]
  _=_:=by rw [hsum]

end WP.V5.OrbitalLeadingPair
