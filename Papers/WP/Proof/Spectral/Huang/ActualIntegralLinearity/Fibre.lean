import Papers.WP.Proof.Spectral.Huang.ActualTestLinearity
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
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
/-- Genuine signed decomposition at the SAME actual root WP measure.
Positive and negative integrability are supplied internally. -/
theorem average_pos_sub_neg (h a k:ℕ)(st:Stable h (a+k))(hk:1≤k)
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 huangCarrierFibre G M h a k st L f T=
  huangCarrierFibre G M h a k st L (fun t=>max (f t) 0) T-
  huangCarrierFibre G M h a k st L (fun t=>max (-f t) 0) T:=by
 by_cases hx:∀i,0<L i
 · have hr:=Classical.intrinsic_fibre_source W0 Slices M N
   have hp:=((hr.choose_spec.2 h a k st hk _ T B (huangTest_pos_part hf)).2 L hx).1
   have hn:=((hr.choose_spec.2 h a k st hk _ T B (huangTest_neg_part hf)).2 L hx).1
   simp only [huangCarrierFibre,dite_eq_left hx]
   have he:(fun X=>huangFillingOrbital (M.realize h a k st L hx X) f T)=
    (fun X=>huangFillingOrbital (M.realize h a k st L hx X) (fun t=>max (f t) 0) T-
     huangFillingOrbital (M.realize h a k st L hx X) (fun t=>max (-f t) 0) T):=by
    funext X
    exact fillingOrbital_pos_sub_neg _ f T
   rw [he,integral_sub hp hn,sub_div]
 · simp only [huangCarrierFibre,dite_eq_right hx,sub_zero]

include W0 Slices N in
theorem average_abs_pos_add_neg (h a k:ℕ)(st:Stable h (a+k))(hk:1≤k)
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 huangCarrierFibre G M h a k st L (fun t=>|f t|) T=
  huangCarrierFibre G M h a k st L (fun t=>max (f t) 0) T+
  huangCarrierFibre G M h a k st L (fun t=>max (-f t) 0) T:=by
 by_cases hx:∀i,0<L i
 · have hr:=Classical.intrinsic_fibre_source W0 Slices M N
   have hp:=((hr.choose_spec.2 h a k st hk _ T B (huangTest_pos_part hf)).2 L hx).1
   have hn:=((hr.choose_spec.2 h a k st hk _ T B (huangTest_neg_part hf)).2 L hx).1
   simp only [huangCarrierFibre,dite_eq_left hx]
   have he:(fun X=>huangFillingOrbital (M.realize h a k st L hx X) (fun t=>|f t|) T)=
    (fun X=>huangFillingOrbital (M.realize h a k st L hx X) (fun t=>max (f t) 0) T+
     huangFillingOrbital (M.realize h a k st L hx X) (fun t=>max (-f t) 0) T):=by
    funext X
    exact fillingOrbital_abs_pos_add_neg _ f T
   rw [he,integral_add hp hn,add_div]
 · simp only [huangCarrierFibre,dite_eq_right hx,add_zero]

include W0 Slices N in
/-- Absolute signed average is controlled by the average of the absolute
TEST, after the actual positive/negative WP integral identities. -/
theorem abs_average_le_average_abs (h a k:ℕ)(st:Stable h (a+k))(hk:1≤k)
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 |huangCarrierFibre G M h a k st L f T|≤
  huangCarrierFibre G M h a k st L (fun t=>|f t|) T:=by
 rw [average_pos_sub_neg M W0 Slices N h a k st hk L f T B hf,
  average_abs_pos_add_neg M W0 Slices N h a k st hk L f T B hf]
 have hp:0≤huangCarrierFibre G M h a k st L (fun t=>max (f t) 0) T:=by
  unfold huangCarrierFibre
  split_ifs with hx
  · exact div_nonneg (integral_nonneg (fun X=>fillingOrbital_nonnegative _ _ T
      (fun t=>le_max_right _ _))) ENNReal.toReal_nonneg
  · exact le_refl 0
 have hn:0≤huangCarrierFibre G M h a k st L (fun t=>max (-f t) 0) T:=by
  unfold huangCarrierFibre
  split_ifs with hx
  · exact div_nonneg (integral_nonneg (fun X=>fillingOrbital_nonnegative _ _ T
      (fun t=>le_max_right _ _))) ENNReal.toReal_nonneg
  · exact le_refl 0
 exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp,abs_of_nonneg hn])

include W0 Slices N in
theorem raw_pos_sub_neg (a k:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 rawFibre M a k st L f T=rawFibre M a k st L (fun t=>max (f t) 0) T-
  rawFibre M a k st L (fun t=>max (-f t) 0) T:=by
 simp only [rawFibre_eq_volume_mul_average]
 rw [average_pos_sub_neg M W0 Slices N 0 a k st hk L f T B hf,mul_sub]

include W0 Slices N in
theorem raw_abs_pos_add_neg (a k:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 rawFibre M a k st L (fun t=>|f t|) T=rawFibre M a k st L (fun t=>max (f t) 0) T+
  rawFibre M a k st L (fun t=>max (-f t) 0) T:=by
 simp only [rawFibre_eq_volume_mul_average]
 rw [average_abs_pos_add_neg M W0 Slices N 0 a k st hk L f T B hf,mul_add]

include W0 Slices N in
theorem normalized_pos_sub_neg (a k:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 normalizedFibre M a k st L f T=normalizedFibre M a k st L (fun t=>max (f t) 0) T-
  normalizedFibre M a k st L (fun t=>max (-f t) 0) T:=by
 unfold normalizedFibre
 rw [raw_pos_sub_neg M W0 Slices N a k st hk L f T B hf,mul_sub]

include W0 Slices N in
theorem normalized_abs_pos_add_neg (a k:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 normalizedFibre M a k st L (fun t=>|f t|) T=normalizedFibre M a k st L (fun t=>max (f t) 0) T+
  normalizedFibre M a k st L (fun t=>max (-f t) 0) T:=by
 unfold normalizedFibre
 rw [raw_abs_pos_add_neg M W0 Slices N a k st hk L f T B hf,mul_add]

end WP.V5.AHIntegralLinearity
