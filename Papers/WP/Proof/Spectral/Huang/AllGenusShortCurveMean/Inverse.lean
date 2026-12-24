import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.AllGenus
import Papers.WP.Proof.Spectral.Huang.ShortCurveCountMean.Source

/-! The all-genus completion of the original inverse-short-curve mean.
The existing geometric one-edge/Jacobian comparison is reused unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.Spectral.AllGenusShort
open WP WP.External WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Spectral.InverseShort WP.V5.Spectral.ShortCount
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include Top MI A AC B W Slices M N in
/-- C and N are before EVERY genus/cusp/cutoff, including g=0/1/2 and d=0/1. -/
theorem actual_inverse_short_curve_mean_all_genera (a : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∃N0 : ℕ,3≤N0 ∧
      ∀g n : ℕ,N0≤n→a*(g:ℝ)≤(n:ℝ)→∀d : ℝ,0≤d→d≤1→
        Integrable (fun X : G.Moduli g n (fun _=>0)=>simpleInverseSum (H:=H) X d)
          (wpProbability G g n) ∧
        (∫X : G.Moduli g n (fun _=>0),simpleInverseSum (H:=H) X d
          ∂wpProbability G g n)≤C*(n:ℝ)*d := by
  obtain ⟨K,hK,N0,hN0,hmoment⟩ :=
    WP.V5.Spectral.CuspUniform.actual_full_orbital_uniform_first_moment_all_genera
      Top MI A AC B W Slices M N lowtailBump 2 1 lowtailBump_test lowtailBump.contDiff a ha
  refine ⟨4*Real.exp 1*Real.exp 1*K,by positivity,N0,hN0,?_⟩
  intro g n hn hden d hd hd1
  have hn3 : 3≤n := hN0.trans hn
  have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hInt,hbound⟩ := hmoment g n hn hden
  let O := fun X : G.Moduli g n (fun _=>0)=>huangPrimitiveOrbital H X lowtailBump 2
  have hO : Integrable O (wpProbability G g n) := by
    have he : O=fun X=>(O X/(n:ℝ))*(n:ℝ) := by
      funext X
      exact (div_mul_cancel₀ _ hnp.ne').symm
    rw [he]
    exact hInt.mul_const _
  have hOm : (∫X,|O X| ∂wpProbability G g n)≤K*(n:ℝ) := by
    change (∫X,|O X/(n:ℝ)| ∂wpProbability G g n)≤K at hbound
    simp only [abs_div,abs_of_pos hnp,integral_div] at hbound
    exact (div_le_iff₀ hnp).mp hbound
  have h := inverse_bound_of_actual_bump_moment H Top MI
    (by unfold Stable;omega)
    (by intro he;have hn' := congrArg Prod.snd he;omega)
    (by intro he;have hn' := congrArg Prod.snd he;omega)
    (K*(n:ℝ)) (by positivity) hO hOm d hd hd1
  refine ⟨h.1,h.2.trans_eq ?_⟩
  ring

end WP.V5.Spectral.AllGenusShort
