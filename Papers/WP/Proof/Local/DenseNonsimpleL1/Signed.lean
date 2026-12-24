import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Difference
import Papers.WP.Proof.Local.DenseNonsimpleL1.Source
import Papers.WP.Proof.Local.ActualNonsimpleTestLinearity.Source
import Papers.WP.Proof.Spectral.Huang.ActualIntegralLinearity.Functional

/-! Signed nonsimple concentration uses the two genuine nonnegative
limits. Omega_|f|² is never substituted for Omega_f². -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.DenseNonsimpleL1
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.NonsimpleL2 WP.V5.DenseNonsimpleMean WP.V5.Stage1.OrbitalEndpoint
open WP.V5.OrbitalPartition WP.V5.Stage1.NonsimpleFunctional WP.V5.HuangLinearity
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
  (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
  (Top:MulticurveTopology.{u,v,w,z} G H)
include hcA W0 Slices N Top

theorem original_nonsimple_dense_signed_l2_data
    (gs ns:ℕ→ℕ) (hg:Tendsto gs atTop atTop) 
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
    (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B):
    Tendsto (fun m=>∫X,(nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)-
      criticalNonsimpleFunctional M f T)^2 ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) ∧
    ∀ᶠm in atTop,IsProbabilityMeasure (wpProbability G (gs m) (ns m)) ∧
      AEStronglyMeasurable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ))
        (wpProbability G (gs m) (ns m)) ∧
      Integrable (fun X=>(nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)-
        criticalNonsimpleFunctional M f T)^2) (wpProbability G (gs m) (ns m)):=by
  let fp:ℝ→ℝ:=fun x=>max (f x) 0
  let fn:ℝ→ℝ:=fun x=>max (-f x) 0
  have hp:HuangTest fp T B:=huangTest_pos_part hf
  have hn:HuangTest fn T B:=huangTest_neg_part hf
  have hp0:∀x,0≤fp x:=fun x=>le_max_right _ _
  have hn0:∀x,0≤fn x:=fun x=>le_max_right _ _
  let E(m:ℕ)(X:G.Moduli (gs m) (ns m) (fun _=>0)):ℝ:=
    nonsimpleOrbital (A.model (gs m) (ns m) X) fp T/(ns m:ℝ)-criticalNonsimpleFunctional M fp T
  let F(m:ℕ)(X:G.Moduli (gs m) (ns m) (fun _=>0)):ℝ:=
    nonsimpleOrbital (A.model (gs m) (ns m) X) fn T/(ns m:ℝ)-criticalNonsimpleFunctional M fn T
  have hRaw(m:ℕ):
      (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ))=
      fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) fp T/(ns m:ℝ)-
        nonsimpleOrbital (A.model (gs m) (ns m) X) fn T/(ns m:ℝ):=by
    funext X
    rw [WP.V5.NonsimpleLinearity.nonsimple_pos_sub_neg,sub_div]
  have hError(m:ℕ):
      (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)-criticalNonsimpleFunctional M f T)=
      fun X=>E m X-F m X:=by
    funext X
    rw [congrFun (hRaw m) X,WP.V5.DenseNonsimpleMean.critical_nonsimple_pos_sub_neg A hcA W0 Slices M N f T B hf]
    dsimp only [E,F]
    ring
  have hE(m:ℕ)(X:G.Moduli (gs m) (ns m) (fun _=>0)):
      nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)-criticalNonsimpleFunctional M f T=
        E m X-F m X:=congrFun (hError m) X
  obtain ⟨_Up,_Lp,_hUp,_hLp,hDp⟩:=original_dense_second_moment_envelope A hcA W0 Slices M N Top
    gs ns hg hd fp T B hp hp0
  obtain ⟨_Un,_Ln,_hUn,_hLn,hDn⟩:=original_dense_second_moment_envelope A hcA W0 Slices M N Top
    gs ns hg hd fn T B hn hn0
  have hD:∀ᶠm in atTop,IsProbabilityMeasure (wpProbability G (gs m) (ns m)) ∧
      AEStronglyMeasurable (E m) (wpProbability G (gs m) (ns m)) ∧
      AEStronglyMeasurable (F m) (wpProbability G (gs m) (ns m)) ∧
      Integrable (fun X=>(E m X)^2) (wpProbability G (gs m) (ns m)) ∧
      Integrable (fun X=>(F m X)^2) (wpProbability G (gs m) (ns m)):=by
    filter_upwards [hDp,hDn] with m hm hn
    have :IsProbabilityMeasure (wpProbability G (gs m) (ns m)):=hm.1
    exact ⟨hm.1,hm.2.1.aestronglyMeasurable.sub aestronglyMeasurable_const,
      hn.2.1.aestronglyMeasurable.sub aestronglyMeasurable_const,
      (centered_square_integral hm.2.1 hm.2.2.1 _).1,
      (centered_square_integral hn.2.1 hn.2.2.1 _).1⟩
  constructor
  · have ht:=square_difference_tendsto _ E F
      (original_nonsimple_dense_centered_l2 A hcA W0 Slices M N Top gs ns hg hd fp T B hp hp0)
      (original_nonsimple_dense_centered_l2 A hcA W0 Slices M N Top gs ns hg hd fn T B hn hn0)
      (hD.mono (fun _ hm=>hm.2))
    simp_rw [hE]
    exact ht
  · filter_upwards [hD,hDp,hDn] with m hm hp hn
    refine ⟨hm.1,?_,?_⟩
    · rw [hRaw]
      exact hp.2.1.aestronglyMeasurable.sub hn.2.1.aestronglyMeasurable
    · simp_rw [hE]
      exact (square_difference_integral hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2).1

theorem original_nonsimple_dense_signed_l1
    (gs ns:ℕ→ℕ) (hg:Tendsto gs atTop atTop) 
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
    (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B):
    Tendsto (fun m=>∫X,|nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)-
      criticalNonsimpleFunctional M f T| ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0):=by
  obtain ⟨h2,hData⟩:=original_nonsimple_dense_signed_l2_data A hcA W0 Slices M N Top gs ns hg hd f T B hf
  exact centered_abs_tendsto_of_square _ _ _ h2 hData

end WP.V5.DenseNonsimpleL1
