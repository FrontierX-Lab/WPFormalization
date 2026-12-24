import Papers.WP.Proof.Spectral.Huang.AllGenusOrbitalMean.Moment
import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.Actual

/-! The genuine finite-genus completion of the existing large-genus
uniform orbital moment. All genera include the sphere and torus. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Spectral.CuspUniform
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

theorem actual_full_orbital_uniform_first_moment_all_genera
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (A:AmbientRealization H)(AC:AmbientCurveCompatibility A Top)
 (B:SourceBundle A AC.complete_domain)(W:ClassicalWPSource B)
 (Slices:ClassicalBorderedSlices W)(M:HuangBorderedModuliFamily.{u,v,w} G)
 (N:NativeBorderedFamilySource Slices M)
 (f:ℝ→ℝ)(T B0:ℝ)(hf:HuangTest f T B0)(hsm:ContDiff ℝ (⊤:ℕ∞) f)
 (a:ℝ)(ha:0 < a):
 ∃C:ℝ,0 < C ∧ ∃N0:ℕ,3 ≤ N0 ∧
   ∀g n:ℕ,N0 ≤ n→a*(g:ℝ) ≤ (n:ℝ)→
   Integrable (fun X:G.Moduli g n (fun _=>0)=>huangPrimitiveOrbital H X f T/(n:ℝ))
     (wpProbability G g n) ∧
   (∫X:G.Moduli g n (fun _=>0),|huangPrimitiveOrbital H X f T/(n:ℝ)|
     ∂wpProbability G g n) ≤ C:=by
 obtain ⟨Cbig,hCbig,G0,_hG0,hBig⟩:=actual_full_orbital_uniform_first_moment
   Top MI A AC B W Slices M N f T B0 hf hsm a ha
 have hFixed:∀g:ℕ,∃Cg:ℝ,0 < Cg ∧ ∃Ng:ℕ,3 ≤ Ng ∧
   ∀n:ℕ,Ng ≤ n→
   Integrable (fun X:G.Moduli g n (fun _=>0)=>huangPrimitiveOrbital H X f T/(n:ℝ))
     (wpProbability G g n) ∧
   (∫X:G.Moduli g n (fun _=>0),|huangPrimitiveOrbital H X f T/(n:ℝ)|
     ∂wpProbability G g n) ≤ Cg:=by
   intro g
   have hr:Tendsto (fun n:ℕ=>(g:ℝ)/(n:ℝ)) atTop (𝓝 0):=
     tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
   obtain ⟨Cg,hCg,hh⟩:=WP.V5.AllGenusOrbital.original_full_orbital_cusp_absolute_moment
     H Top MI A AC B W Slices M N (fun _=>g) id tendsto_id hr f T B0 hf
   obtain ⟨Ng,hNg⟩:=eventually_atTop.mp hh
   refine ⟨Cg,hCg,max 3 Ng,le_max_left _ _,?_⟩
   intro n hn
   have hni:3 ≤ n:=(le_max_left _ _).trans hn
   have hnR:0 < (n:ℝ):=by exact_mod_cast (show 0 < n by omega)
   have hh:=hNg n ((le_max_right _ _).trans hn)
   refine ⟨hh.1.div_const _,?_⟩
   simp only [id_eq] at hh
   simp only [abs_div,abs_of_pos hnR,integral_div]
   exact (div_le_iff₀ hnR).mpr hh.2
 choose Cg hCg Ng hNg3 hNg using (fun j:Fin G0=>hFixed j.val)
 let C:ℝ:=Cbig+∑j:Fin G0,Cg j
 let N0:ℕ:=max 3 (∑j:Fin G0,Ng j)
 have hs:0 ≤ ∑j:Fin G0,Cg j:=Finset.sum_nonneg (fun j _=>(hCg j).le)
 refine ⟨C,by dsimp only [C];linarith,N0,le_max_left _ _,?_⟩
 intro g n hn hden
 by_cases hg:G0 ≤ g
 · obtain ⟨hi,hb⟩:=hBig g hg n hden
   exact ⟨hi,hb.trans (by dsimp only [C];linarith)⟩
 · let j:Fin G0:=⟨g,by omega⟩
   have hjN:Ng j ≤ ∑q:Fin G0,Ng q:=
     Finset.single_le_sum (fun q _=>Nat.zero_le (Ng q)) (Finset.mem_univ j)
   have hji:Ng j ≤ n:=hjN.trans ((le_max_right _ _).trans hn)
   obtain ⟨hi,hb⟩:=hNg j n hji
   have hjC:Cg j ≤ ∑q:Fin G0,Cg q:=
     Finset.single_le_sum (fun q _=>(hCg q).le) (Finset.mem_univ j)
   exact ⟨hi,hb.trans (by dsimp only [C];linarith)⟩

end WP.V5.Spectral.CuspUniform
