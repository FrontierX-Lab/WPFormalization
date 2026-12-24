import Papers.WP.Proof.Spectral.Huang.Identification.FiniteOrbitalRemainder
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.FiniteCoefficientError

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalBorderedRetained
open WP WP.External WP.V5.Spectral.RetainedProof Set MeasureTheory Finset Real Filter
open WP.V5.Spectral.RawFollowup
open WP.V5.Spectral.CoefficientIdentification WP.V5.Spectral.CriticalCountProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped _root_.Topology


theorem actual_finite_orbital_fixed_remainder {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (n R:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    ∃D:ℝ,0<D ∧ ∃g₀:ℕ,∀g≥g₀,0<(g:ℝ) ∧
      |huangOrbitalExpectation G H g n f T-∑j∈range (R+1),finiteOrbitalSeries G A n R f T j/(g:ℝ)^j| ≤
        D/(g:ℝ)^(R+1) := by
  obtain ⟨C,hC,hmain⟩:=actual_finite_orbital_allE G H A Bsrc Wsrc Dsrc
  obtain ⟨K,hK,htail⟩:=actual_fixed_tail_bounds P G n R T hf.1
  let ρ:=huangOrder R T
  let V:ℝ:=((C*ρ:ℕ):ℝ)^(C*ρ)
  let D:ℝ:=(K+(n+1:ℝ)^(R+2)*V)*V*exp (3*T)*B
  have hB:=hf.2.1
  have hD:0 ≤ D:=by dsimp [D,V];positivity
  have hdom:∀ᶠg:ℕ in atTop,((C*ρ:ℕ):ℝ)^C*(n+1:ℝ) ≤ (g:ℝ):=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)
  have he:∀ᶠg:ℕ in atTop,0<(g:ℝ) ∧
      |huangOrbitalExpectation G H g n f T-∑j∈range (R+1),finiteOrbitalSeries G A n R f T j/(g:ℝ)^j| ≤
        (D+1)/(g:ℝ)^(R+1):=by
    filter_upwards [htail,hdom,eventually_ge_atTop (R+3),whole_carrier_cutoff_eventually n T] with g ht hd hg hw
    have hg3:3 ≤ g:=by omega
    have hN:2*R<ambientFactorialIndex g n:=by unfold ambientFactorialIndex;omega
    have hE:0 ≤ K/(g:ℝ)^(R+1):=by positivity
    have hh:=hmain g n R f T B (K/(g:ℝ)^(R+1)) hg3 hf hd hN hw hE ht.1 ht.2
    refine ⟨by exact_mod_cast (show 0<g by omega),?_⟩
    rw [finite_orbital_series_sum]
    calc
      _ = |huangOrbitalExpectation G H g n f T-huangLeadingOrbital f-
          ∑j∈Icc 1 R,actualFiniteOrbitalCoefficient G A n R j f T/(g:ℝ)^j|:=by congr 1;ring
      _ ≤ (K/(g:ℝ)^(R+1)+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*V)*V*exp (3*T)*B:=hh
      _ = D/(g:ℝ)^(R+1):=by dsimp [D];ring
      _ ≤ _:=div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨g₀,hg₀⟩:=eventually_atTop.mp he
  exact ⟨D+1,by positivity,g₀,hg₀⟩

end WP.V5.Spectral.NormalBorderedRetained
