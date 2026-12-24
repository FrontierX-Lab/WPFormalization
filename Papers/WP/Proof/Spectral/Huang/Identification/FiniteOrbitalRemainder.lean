import Papers.WP.Proof.Spectral.Huang.Identification.FiniteOrbitalSeries
import Papers.WP.Proof.Spectral.Huang.Identification.FixedAllTailBoundsActual

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External RetainedProof CriticalCountProof Filter Finset Real
open scoped Topology

lemma whole_carrier_cutoff_eventually (n:ℕ)(T:ℝ) :
    ∀ᶠg:ℕ in atTop,T<Real.pi*((g:ℝ)-1+(n:ℝ)/2) := by
  have he:∀ᶠg:ℕ in atTop,T/Real.pi+1<(g:ℝ):=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop _)
  filter_upwards [he] with g hg
  have hh:T/Real.pi<(g:ℝ)-1+(n:ℝ)/2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h:=(div_lt_iff₀ Real.pi_pos).mp hh
  simpa only [mul_comm] using h

/-- Actual fixed-order inverse-genus remainder of the literal finite coefficient
vector, obtained from the genuinely proved fixed-n raw tails. -/
theorem actual_finite_orbital_fixed_remainder {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (n R:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    ∃D:ℝ,0<D ∧ ∃g₀:ℕ,∀g≥g₀,0<(g:ℝ) ∧
      |huangOrbitalExpectation G H g n f T-∑j∈range (R+1),finiteOrbitalSeries G A n R f T j/(g:ℝ)^j| ≤
        D/(g:ℝ)^(R+1) := by
  obtain ⟨C,hC,hmain⟩:=actual_finite_orbital_allE G H A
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

end WP.V5.Spectral.CoefficientIdentification
