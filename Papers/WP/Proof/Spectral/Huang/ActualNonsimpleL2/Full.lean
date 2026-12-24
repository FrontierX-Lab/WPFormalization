import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Signed
import Papers.WP.Proof.Spectral.ActualOrbitalSplit.Literal
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Definitions

/-! Actual Eq(19.4), with full positive repetitions and both orientations.
The simple L1 theorem is reused; the nonsimple L2 proof is actual source OWN. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.NonsimpleL2
open WP WP.External WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.PositiveFunctional WP.V5.ActualOrbitalSplit WP.Task2.CoefficientsWindows

/-- COMPLETE actual orbital Eq(19.4) for the same normal source and M.
Integrability is genuine, and the centered value is the literal full
Omega, with the original g normalization and no extra lambda or two. -/
theorem original_full_orbital_l1
    {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G)(Top:MulticurveTopology.{u,v,w,z} G H)
    (MI:MirzakhaniIntegration G H Top)(A:AmbientRealization H)
    (AC:AmbientCurveCompatibility A Top)(SB:SourceBundle A AC.complete_domain)
    (W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
    (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)
    (hsm:ContDiff ℝ (⊤:ℕ∞) f):
    (∀ᶠm in atTop,Integrable (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
      huangPrimitiveOrbital H X f T/(gs m:ℝ)) (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      |huangPrimitiveOrbital H X f T/(gs m:ℝ)-orbitalFunctional M lam f T|
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0):=by
  have hcompact:HasCompactSupport f:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-T) (b:=T))
    intro x hx
    exact abs_le.mp (le_of_not_gt (fun h=>hx (hf.2.2.2.2.2 x h)))
  have hS:=positive_simple_orbital_L1 H Top MI A AC SB gs ns hg lam hlam hd f hsm hcompact hf.2.2.2.1
  have hNS:=original_nonsimple_signed_l1 A AC.complete_domain W0 Slices M N Top gs ns hg lam hlam hd f T B hf
  have hD:=(original_nonsimple_signed_l2_data A AC.complete_domain W0 Slices M N Top gs ns hg lam hlam hd f T B hf).2
  let ES(m:ℕ)(X:G.Moduli (gs m) (ns m) (fun _=>0)):ℝ:=fullStatistic H f X/(gs m:ℝ)-fullLimit P G lam f
  let EN(m:ℕ)(X:G.Moduli (gs m) (ns m) (fun _=>0)):ℝ:=
    nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(gs m:ℝ)-nonsimpleFunctional M lam f T
  have he(m:ℕ):
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
        huangPrimitiveOrbital H X f T/(gs m:ℝ)-orbitalFunctional M lam f T)=
      fun X=>ES m X+EN m X:=by
    funext X
    rw [original_orbital_eq_simple_add_nonsimple A Top AC X f T B hf,add_div]
    unfold orbitalFunctional
    dsimp only [ES,EN]
    ring
  have hInts:∀ᶠm in atTop,Integrable (ES m) (wpProbability G (gs m) (ns m)) ∧
      Integrable (EN m) (wpProbability G (gs m) (ns m)) ∧
      IsProbabilityMeasure (wpProbability G (gs m) (ns m)):=by
    filter_upwards [hS.2.1,hD] with m hs hn
    have :IsProbabilityMeasure (wpProbability G (gs m) (ns m)):=hn.1
    refine ⟨hs.sub (integrable_const _),?_,hn.1⟩
    exact ((memLp_two_iff_integrable_sq (hn.2.1.sub aestronglyMeasurable_const)).mpr hn.2.2).integrable (by norm_num)
  constructor
  · filter_upwards [hInts] with m hm
    have :IsProbabilityMeasure (wpProbability G (gs m) (ns m)):=hm.2.2
    have hi:Integrable (fun X=>huangPrimitiveOrbital H X f T/(gs m:ℝ)-orbitalFunctional M lam f T)
        (wpProbability G (gs m) (ns m)):=by rw [he];exact hm.1.add hm.2.1
    have hplus:=hi.add (integrable_const (orbitalFunctional M lam f T))
    exact hplus.congr (Eventually.of_forall (fun _=>sub_add_cancel _ _))
  · have hU:Tendsto (fun m=>(∫X,|ES m X| ∂wpProbability G (gs m) (ns m))+
        (∫X,|EN m X| ∂wpProbability G (gs m) (ns m))) atTop (𝓝 0):=by
      simpa only [add_zero] using hS.2.2.add hNS
    apply squeeze_zero' (Eventually.of_forall (fun m=>integral_nonneg (fun X=>abs_nonneg _))) ?_ hU
    filter_upwards [hInts] with m hm
    have ha:Integrable (fun X=>|ES m X+EN m X|) (wpProbability G (gs m) (ns m)):=
      (hm.1.add hm.2.1).abs
    have hb:Integrable (fun X=>|ES m X|+|EN m X|) (wpProbability G (gs m) (ns m)):=
      hm.1.abs.add hm.2.1.abs
    have hle:=integral_mono ha hb (fun X=>abs_add_le (ES m X) (EN m X))
    have hsum:(∫X,|ES m X|+|EN m X| ∂wpProbability G (gs m) (ns m))=
        (∫X,|ES m X| ∂wpProbability G (gs m) (ns m))+
        (∫X,|EN m X| ∂wpProbability G (gs m) (ns m)):=integral_add hm.1.abs hm.2.1.abs
    change (∫X,|(fun Y=>huangPrimitiveOrbital H Y f T/(gs m:ℝ)-orbitalFunctional M lam f T) X|
      ∂wpProbability G (gs m) (ns m))≤_
    rw [he,←hsum]
    exact hle

end WP.V5.NonsimpleL2
