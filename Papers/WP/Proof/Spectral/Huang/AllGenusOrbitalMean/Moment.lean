import Papers.WP.Proof.Spectral.Huang.AllGenusOrbitalMean.Mean

/-! The actual full compact-orbital absolute budget on the cusp scale.
The budget comes from the signed Borel first mean of the absolute test,
not from the legacy carrier structure's orbital-integrability field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Topology
namespace WP.V5.AllGenusOrbital
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Spectral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.OrbitalEndpoint

/-- ALL positive repetitions, including the original length/sinh factor. -/
theorem original_orbital_abs_le_absolute_test
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (H:HyperbolicCurveGeometry.{u,v,w} G){g n:ℕ}
 (X:G.Moduli g n (fun _=>0))(f:ℝ→ℝ)(T:ℝ):
 |huangPrimitiveOrbital H X f T|≤huangPrimitiveOrbital H X (fun t=>|f t|) T:=by
 unfold huangPrimitiveOrbital
 calc
  _≤∑gamma∈H.shortPrimitive X T,
    |∑nu∈Finset.Icc 1 ⌊T/H.length gamma⌋₊,
      H.length gamma*f ((nu:ℝ)*H.length gamma)/Real.sinh ((nu:ℝ)*H.length gamma/2)|:=
    Finset.abs_sum_le_sum_abs _ _
  _≤∑gamma∈H.shortPrimitive X T,∑nu∈Finset.Icc 1 ⌊T/H.length gamma⌋₊,
    |H.length gamma*f ((nu:ℝ)*H.length gamma)/Real.sinh ((nu:ℝ)*H.length gamma/2)|:=by
    apply Finset.sum_le_sum
    intro gamma _
    exact Finset.abs_sum_le_sum_abs _ _
  _=_:=by
    apply Finset.sum_congr rfl
    intro gamma _
    apply Finset.sum_congr rfl
    intro nu _
    have hlen:=H.length_pos gamma
    rw [abs_div,abs_mul,abs_of_pos (H.length_pos gamma),
      abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]

/-- A fixed-test budget valid for every genus sequence, including arbitrary
sphere/torus indices. The displayed constant depends only on the original limiting functional and
the fixed test, independently of the source sequence.
No desired orbital bound or integrability premise is supplied. -/
theorem original_full_orbital_cusp_absolute_moment_fixed_bound
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (H:HyperbolicCurveGeometry.{u,v,w} G)(Top:MulticurveTopology.{u,v,w,z} G H)
 (MI:MirzakhaniIntegration G H Top)(A:AmbientRealization H)
 (AC:AmbientCurveCompatibility A Top)(SB:SourceBundle A AC.complete_domain)
 (W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 ∀ᶠi in atTop,
   Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>huangPrimitiveOrbital H X f T)
     (wpProbability G (gs i) (ns i)) ∧
   (∫X:G.Moduli (gs i) (ns i) (fun _=>0),|huangPrimitiveOrbital H X f T|
     ∂wpProbability G (gs i) (ns i))≤(|criticalOrbitalFunctional M (fun t=>|f t|) T|+1)*(ns i:ℝ):=by
 have hi:=original_full_orbital_cusp_first_mean H Top MI A AC SB W0 Slices M N
   gs ns hn hr f T B hf
 have ha:=original_full_orbital_cusp_first_mean H Top MI A AC SB W0 Slices M N
   gs ns hn hr (fun t=>|f t|) T B (WP.V5.HuangLinearity.huangTest_abs hf)
 let m:=criticalOrbitalFunctional M (fun t=>|f t|) T
 have he:∀ᶠi in atTop,(∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   huangPrimitiveOrbital H X (fun t=>|f t|) T/(ns i:ℝ)
   ∂wpProbability G (gs i) (ns i)) < m+1:=
   (tendsto_order.mp ha.2).2 (m+1) (by dsimp only [m];linarith)
 filter_upwards [hi.1,ha.1,he,hn.eventually_ge_atTop 1] with i hfi hai hei hni
 have hnp:0 < (ns i:ℝ):=by exact_mod_cast (show 0 < ns i by omega)
 have hun:Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>huangPrimitiveOrbital H X f T)
   (wpProbability G (gs i) (ns i)):=by
   apply (hfi.mul_const (ns i:ℝ)).congr
   exact Eventually.of_forall (fun X=>by dsimp only;field_simp)
 refine ⟨hun,?_⟩
 have hle:(∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   |huangPrimitiveOrbital H X f T/(ns i:ℝ)| ∂wpProbability G (gs i) (ns i))≤|m|+1:=by
   have hb:=integral_mono hfi.abs hai (fun X=>by
     rw [abs_div,abs_of_pos hnp]
     exact div_le_div_of_nonneg_right (original_orbital_abs_le_absolute_test H X f T) hnp.le)
   exact hb.trans (hei.le.trans (by linarith [le_abs_self m]))
 simp only [abs_div,abs_of_pos hnp,integral_div] at hle
 exact (div_le_iff₀ hnp).mp hle

/-- A fixed-test budget valid for every genus sequence, including arbitrary
sphere/torus indices. The constant is chosen BEFORE the eventual sample.
No desired orbital bound or integrability premise is supplied. -/
theorem original_full_orbital_cusp_absolute_moment
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (H:HyperbolicCurveGeometry.{u,v,w} G)(Top:MulticurveTopology.{u,v,w,z} G H)
 (MI:MirzakhaniIntegration G H Top)(A:AmbientRealization H)
 (AC:AmbientCurveCompatibility A Top)(SB:SourceBundle A AC.complete_domain)
 (W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 ∃C:ℝ,0 < C ∧ ∀ᶠi in atTop,
   Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>huangPrimitiveOrbital H X f T)
     (wpProbability G (gs i) (ns i)) ∧
   (∫X:G.Moduli (gs i) (ns i) (fun _=>0),|huangPrimitiveOrbital H X f T|
     ∂wpProbability G (gs i) (ns i))≤C*(ns i:ℝ):= by
  refine ⟨|criticalOrbitalFunctional M (fun t => |f t|) T| + 1, by positivity, ?_⟩
  exact original_full_orbital_cusp_absolute_moment_fixed_bound
    H Top MI A AC SB W0 Slices M N gs ns hn hr f T B hf

end WP.V5.AllGenusOrbital
