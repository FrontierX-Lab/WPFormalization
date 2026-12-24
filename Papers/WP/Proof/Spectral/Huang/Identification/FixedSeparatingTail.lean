import Papers.WP.Proof.Spectral.Huang.Identification.FixedPatternTail
import Papers.WP.Proof.Spectral.Huang.Identification.SeparatingBoundaryEnvelope
import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingRawComplete

noncomputable section
universe u v
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External RawFollowup Filter Finset Real

/-- Fixed-n genuine ordered separating tail, including the actual boundary
exponential. Only the same independent arithmetic eventualities are inputs. -/
theorem actual_fixed_separating_tail_from_numerics (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (hdomain:∀n m R:ℕ,∀ᶠg:ℕ in atTop,RawTailDomain g n m R (fixedTailCut n g))
    (hdecay:∀a K:ℝ,0<a → 0 ≤ K → ∀q:ℕ,∀ᶠg:ℕ in atTop,K*(g:ℝ)^q*exp (-a*g) ≤ 1)
    (n R:ℕ) : ∃K:ℝ,0 ≤ K ∧ ∀ᶠg:ℕ in atTop,∀x:ℝ,0 ≤ x →
      orderedSeparatingTail G g n (R+1) x ≤ K/(g:ℝ)^(R+1)*exp x := by
  obtain ⟨κ,hκ,B,hB,hraw⟩:=huang_separating_raw_proved G
  let Θ:=fixedRetainedTheta κ n
  let r:=R+1
  let Knear:ℝ:=12*B*Θ*(r.factorial:ℝ)*(n+1:ℝ)^(r+1)
  let A:ℝ:=B*Θ*2^n
  let Kdeep:ℝ:=2*A
  let α:=fixedTailSlope n
  have hB0:0 ≤ B:=by linarith
  have hΘ0:0 ≤ Θ:=by dsimp [Θ,fixedRetainedTheta];positivity
  have hKnear:0 ≤ Knear:=by dsimp [Knear];positivity
  have hA:0 ≤ A:=by dsimp [A];positivity
  have hKd:0 ≤ Kdeep:=by dsimp [Kdeep];positivity
  have hα:0<α:=fixed_tail_slope_pos n
  refine ⟨Knear+1,by positivity,?_⟩
  filter_upwards [hdomain n 1 R,hdecay α Kdeep hα hKd (1+r),eventually_ge_atTop (3:ℕ)] with g hd hsmall hg
  obtain ⟨hΘ,hΘinv⟩:=fixed_retained_theta_admissible κ n g hκ hg
  have hdr:RawTailDomain g n 1 (r-1) (fixedTailCut n g):=by simpa only [r,Nat.add_sub_cancel] using hd
  obtain ⟨hnear,hdeep,hbin,_hlog⟩:=hraw g n r (fixedTailCut n g) Θ hg (by dsimp [r];omega) hdr hΘ hΘinv
  have hng:g ≤ ambientFactorialIndex g n:=hd.2.1
  have heq:α*(ambientFactorialIndex g n:ℝ)=
      (ambientFactorialIndex g n:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ)):=by dsimp [α,fixedTailSlope];ring
  have hbin':exp (α*(ambientFactorialIndex g n:ℝ)) ≤ (Nat.choose (ambientFactorialIndex g n) (fixedTailCut n g):ℝ):=by
    rw [heq]
    exact hbin
  have hdeep':separatingDeepTail G g n r (fixedTailCut n g) ≤ Kdeep*(g:ℝ)*exp (-α*g):=by
    calc
      _ ≤ B*Θ*(g+1:ℝ)*2^n/(Nat.choose (ambientFactorialIndex g n) (fixedTailCut n g):ℝ):=hdeep
      _ = A*(g+1:ℝ)/(Nat.choose (ambientFactorialIndex g n) (fixedTailCut n g):ℝ):=by dsimp [A];ring
      _ ≤ _:=linear_deep_from_binomial_exp A α g (ambientFactorialIndex g n) (fixedTailCut n g)
        hA hα.le (by omega) hng hbin'
  have hgpos:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
  have hinv:separatingDeepTail G g n r (fixedTailCut n g) ≤ 1/(g:ℝ)^r:=by
    apply hdeep'.trans
    simpa only [pow_one] using polynomial_deep_to_inverse Kdeep α (g:ℝ) 1 r hgpos hsmall
  have hnear':separatingNearTail G g n r (fixedTailCut n g) ≤ Knear/(g:ℝ)^r:=by
    calc
      _ ≤ 12*B*Θ*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1):=hnear
      _ = _:=by dsimp [Knear];ring
  have hzero:orderedSeparatingTail G g n r 0 ≤ (Knear+1)/(g:ℝ)^r:=by
    rw [orderedSeparatingTail_split G g n r (fixedTailCut n g)]
    exact (add_le_add hnear' hinv).trans_eq (by ring)
  intro x hx
  exact (actual_ordered_separating_boundary_upper G g n r x hx).trans
    (mul_le_mul_of_nonneg_right hzero (exp_pos _).le)

end WP.V5.Spectral.CoefficientIdentification
