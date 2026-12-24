import Papers.WP.Proof.Spectral.Huang.Identification.FixedTailNumerics
import Papers.WP.Proof.Spectral.Huang.Raw.CarrierRawComplete

noncomputable section
universe u v
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External RawFollowup Filter Finset Real

def fixedTailCut (n g:ℕ) : ℕ := ⌊(ambientFactorialIndex g n:ℝ)/(64*(n+1:ℝ))⌋₊
def fixedTailSlope (n:ℕ) : ℝ := log (64*(n+1:ℝ))/(128*(n+1:ℝ))

lemma fixed_tail_slope_pos (n:ℕ) : 0<fixedTailSlope n := by
  have hlog:0<log (64*(n+1:ℝ)):=log_pos (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  exact div_pos hlog (by positivity)

/-- Genuine fixed-n actual raw-tail consequence. Its two inputs are solely
independent elementary numeric eventualities, separately proved in the scalar
package; they contain no WP/tail/coefficient conclusion. -/
theorem actual_fixed_pattern_tail_from_numerics (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (hdomain:∀n m R:ℕ,∀ᶠg:ℕ in atTop,RawTailDomain g n m R (fixedTailCut n g))
    (hdecay:∀a K:ℝ,0<a → 0 ≤ K → ∀q:ℕ,∀ᶠg:ℕ in atTop,K*(g:ℝ)^q*exp (-a*g) ≤ 1)
    (n h a k R:ℕ)(hk:1 ≤ k)(hst:3 ≤ 2*h+a+k) :
    ∃K:ℝ,0 ≤ K ∧ ∀p:CarrierPattern k,∀ᶠg:ℕ in atTop,
      patternTail G p g n h a R ≤ K/(g:ℝ)^(R+1) := by
  obtain ⟨κ,hκ,C,hC,hraw⟩:=huang_raw_tail_bounds_proved G
  let Θ:=fixedRetainedTheta κ n
  let t:=carrierOrder h a k R
  let Knear:ℝ:=Θ*((C*t:ℕ):ℝ)^(8*t)*(n+1:ℝ)^(R+2)
  have hΘ0:0 ≤ Θ:=by dsimp [Θ,fixedRetainedTheta];positivity
  have hKnear:0 ≤ Knear:=by dsimp [Knear];positivity
  refine ⟨Knear+1,by positivity,?_⟩
  intro p
  let b:=p.blocks.card
  let A:ℝ:=Θ*((C*t:ℕ):ℝ)^(3*t)*(b+1:ℝ)^n
  let Kdeep:ℝ:=A*4^(2*b)
  let α:=fixedTailSlope n
  have hA:0 ≤ A:=by dsimp [A];positivity
  have hKd:0 ≤ Kdeep:=by dsimp [Kdeep];positivity
  have hα:0<α:=fixed_tail_slope_pos n
  filter_upwards [hdomain n (carrierComplexity h a k) R,
    hdecay α Kdeep hα hKd (2*b+(R+1)),eventually_ge_atTop (3:ℕ)] with g hd hsmall hg
  obtain ⟨hΘ,hΘinv⟩:=fixed_retained_theta_admissible κ n g hκ hg
  obtain ⟨hbin,hper⟩:=hraw g n h a k R (fixedTailCut n g) Θ hg hk hst hd hΘ hΘinv
  obtain ⟨hnear,hdeep,_hlog⟩:=hper p
  have hng:g ≤ ambientFactorialIndex g n:=hd.2.1
  have hN:ambientFactorialIndex g n ≤ 3*g:=hd.2.2.1
  have heq:α*(ambientFactorialIndex g n:ℝ)=
      (ambientFactorialIndex g n:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ)):=by dsimp [α,fixedTailSlope];ring
  have hbin':exp (α*(ambientFactorialIndex g n:ℝ)) ≤ (Nat.choose (ambientFactorialIndex g n) (fixedTailCut n g):ℝ):=by
    rw [heq]
    exact hbin
  have hdeep':patternDeepTail G p g n h a R (fixedTailCut n g) ≤
      Kdeep*(g:ℝ)^(2*b)*exp (-α*g):=
    hdeep.trans (carrier_deep_from_binomial_exp A α g (ambientFactorialIndex g n) b
      (fixedTailCut n g) hA hα.le (by omega) hng hN hbin')
  have hginv:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
  have hinv:patternDeepTail G p g n h a R (fixedTailCut n g) ≤ 1/(g:ℝ)^(R+1):=
    hdeep'.trans (polynomial_deep_to_inverse Kdeep α (g:ℝ) (2*b) (R+1) hginv hsmall)
  have hnear':patternNearTail G p g n h a R (fixedTailCut n g) ≤ Knear/(g:ℝ)^(R+1):=by
    calc
      _ ≤ Θ*((C*t:ℕ):ℝ)^(8*t)/(g:ℝ)^(R+1)*(n+1:ℝ)^(R+2):=hnear
      _ = _:=by dsimp [Knear];ring
  rw [patternTail_split G p g n h a R (fixedTailCut n g)]
  exact (add_le_add hnear' hinv).trans_eq (by ring)

end WP.V5.Spectral.CoefficientIdentification
