import Papers.WP.Proof.Spectral.Huang.ActualIntegralLinearity.Fibre

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.AHIntegralLinearity
open WP WP.External WP.V5.Spectral WP.V5.Stage1.NonsimpleFunctional
open WP.V5.HuangLinearity
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- The SAME printed type functional respects signed decomposition. Genuine
full-length L1 of both terms is proved before integral_sub is applied. -/
theorem type_pos_sub_neg (a k:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 typeFunctional M a k st lam f T=
  typeFunctional M a k st lam (fun t=>max (f t) 0) T-
  typeFunctional M a k st lam (fun t=>max (-f t) 0) T:=by
 have hr:=Classical.intrinsic_fibre_source W0 Slices M N
 have hp:=weightedFibre_integrable M hr a k st hk _ T B (huangTest_pos_part hf) lam hlam
 have hn:=weightedFibre_integrable M hr a k st hk _ T B (huangTest_neg_part hf) lam hlam
 have he:(fun L:Fin k→ℝ=>normalizedFibre M a k st L f T*capWeight P G lam L)=
  (fun L=>normalizedFibre M a k st L (fun t=>max (f t) 0) T*capWeight P G lam L-
   normalizedFibre M a k st L (fun t=>max (-f t) 0) T*capWeight P G lam L):=by
  funext L
  rw [normalized_pos_sub_neg M W0 Slices N a k st hk L f T B hf]
  exact sub_mul _ _ _
 unfold typeFunctional
 rw [he,integral_sub hp hn,mul_sub]

include W0 Slices N in
theorem type_abs_pos_add_neg (a k:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 typeFunctional M a k st lam (fun t=>|f t|) T=
  typeFunctional M a k st lam (fun t=>max (f t) 0) T+
  typeFunctional M a k st lam (fun t=>max (-f t) 0) T:=by
 have hr:=Classical.intrinsic_fibre_source W0 Slices M N
 have hp:=weightedFibre_integrable M hr a k st hk _ T B (huangTest_pos_part hf) lam hlam
 have hn:=weightedFibre_integrable M hr a k st hk _ T B (huangTest_neg_part hf) lam hlam
 have he:(fun L:Fin k→ℝ=>normalizedFibre M a k st L (fun t=>|f t|) T*capWeight P G lam L)=
  (fun L=>normalizedFibre M a k st L (fun t=>max (f t) 0) T*capWeight P G lam L+
   normalizedFibre M a k st L (fun t=>max (-f t) 0) T*capWeight P G lam L):=by
  funext L
  rw [normalized_abs_pos_add_neg M W0 Slices N a k st hk L f T B hf]
  exact add_mul _ _ _
 unfold typeFunctional
 rw [he,integral_add hp hn,mul_add]

include W0 Slices N in
/-- The original infinite type series is genuinely finite-supported for
all three SAME-T tests before the finite-sum subtraction is performed. -/
theorem omega_pos_sub_neg (lam:ℝ)(hlam:0<lam)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 nonsimpleFunctional M lam f T=
  nonsimpleFunctional M lam (fun t=>max (f t) 0) T-
  nonsimpleFunctional M lam (fun t=>max (-f t) 0) T:=by
 have hr:=Classical.intrinsic_fibre_source W0 Slices M N
 rw [nonsimpleFunctional_eq_finite M hr f T B hf,
  nonsimpleFunctional_eq_finite M hr _ T B (huangTest_pos_part hf),
  nonsimpleFunctional_eq_finite M hr _ T B (huangTest_neg_part hf),←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro q _
 unfold typeContribution
 split_ifs with h
 · exact type_pos_sub_neg M W0 Slices N q.1 q.2 h.1 h.2 lam hlam f T B hf
 · simp only [sub_zero]

include W0 Slices N in
theorem omega_abs_pos_add_neg (lam:ℝ)(hlam:0<lam)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 nonsimpleFunctional M lam (fun t=>|f t|) T=
  nonsimpleFunctional M lam (fun t=>max (f t) 0) T+
  nonsimpleFunctional M lam (fun t=>max (-f t) 0) T:=by
 have hr:=Classical.intrinsic_fibre_source W0 Slices M N
 rw [nonsimpleFunctional_eq_finite M hr _ T B (huangTest_abs hf),
  nonsimpleFunctional_eq_finite M hr _ T B (huangTest_pos_part hf),
  nonsimpleFunctional_eq_finite M hr _ T B (huangTest_neg_part hf),←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro q _
 unfold typeContribution
 split_ifs with h
 · exact type_abs_pos_add_neg M W0 Slices N q.1 q.2 h.1 h.2 lam hlam f T B hf
 · simp only [add_zero]

end WP.V5.AHIntegralLinearity
