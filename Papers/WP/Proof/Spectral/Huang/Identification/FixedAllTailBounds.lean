import Papers.WP.Proof.Spectral.Huang.Identification.FixedCarrierBoundaryTail
import Papers.WP.Proof.Spectral.Huang.Identification.FixedSeparatingTail

noncomputable section
universe u v
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External Filter Real

/-- The two literal source all-E premises, packaged only as a transparent
proposition about the fixed actual volumes and tails. -/
def ActualTailBounds {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (g n R:ℕ)(T E:ℝ) : Prop :=
  (∀h a k:ℕ,1 ≤ k → Stable h (a+k) → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
    ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
      E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) ∧
  ∀x:ℝ,0 ≤ x → orderedSeparatingTail G g n (R+1) x ≤ E*exp x

/-- Actual fixed-n raw tails have one common O(g^(-R-1)) constant across the
full finite type exhaustion and the ordered separating component. -/
theorem actual_fixed_tail_bounds_from_numerics (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (hdomain:∀n m R:ℕ,∀ᶠg:ℕ in atTop,RawTailDomain g n m R (fixedTailCut n g))
    (hdecay:∀a K:ℝ,0<a → 0 ≤ K → ∀q:ℕ,∀ᶠg:ℕ in atTop,K*(g:ℝ)^q*exp (-a*g) ≤ 1)
    (n R:ℕ)(T:ℝ)(hT:0 ≤ T) : ∃K:ℝ,0 ≤ K ∧
      ∀ᶠg:ℕ in atTop,ActualTailBounds G g n R T (K/(g:ℝ)^(R+1)) := by
  obtain ⟨A,hA,hcarrier⟩:=actual_fixed_all_carrier_tails_from_numerics P G hdomain hdecay n R T hT
  obtain ⟨B,hB,hsep⟩:=actual_fixed_separating_tail_from_numerics P G hdomain hdecay n R
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hcarrier,hsep] with g hc hs
  have hAd:A/(g:ℝ)^(R+1) ≤ (A+B)/(g:ℝ)^(R+1):=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hBd:B/(g:ℝ)^(R+1) ≤ (A+B)/(g:ℝ)^(R+1):=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  constructor
  · intro h a k hk hst hm x hx
    apply (hc h a k hk hst hm x hx).trans
    have hΛ:0 ≤ ∑i,x i:=Finset.sum_nonneg (fun i _=>hx i)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAd (by positivity)) (exp_pos _).le
  · intro x hx
    exact (hs x hx).trans (mul_le_mul_of_nonneg_right hBd (exp_pos _).le)

end WP.V5.Spectral.CoefficientIdentification
