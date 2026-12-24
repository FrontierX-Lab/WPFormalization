import Papers.WP.Proof.HigherOrder.FirstExtractedCorrection
import Papers.WP.Proof.Analysis.FiniteExpTaylor
import Mathlib.Topology.Algebra.MvPolynomial
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

def shiftedGaussianR {R:Type*} [CommRing R] [Algebra ℝ R] (q:ℕ) (F:Polynomial R) : R :=
  F.sum (fun n a => a*algebraMap ℝ R (gaussianMoment (n+q)))

lemma shiftedGaussianR_add {R:Type*} [CommRing R] [Algebra ℝ R]
    (q:ℕ) (F G:Polynomial R) : shiftedGaussianR q (F+G)=shiftedGaussianR q F+shiftedGaussianR q G := by
  unfold shiftedGaussianR
  exact Polynomial.sum_add_index F G _ (by simp) (by intros;ring)

lemma shiftedGaussianR_monomial {R:Type*} [CommRing R] [Algebra ℝ R]
    (q n:ℕ) (a:R) : shiftedGaussianR q (Polynomial.monomial n a)=a*algebraMap ℝ R (gaussianMoment (n+q)) := by
  unfold shiftedGaussianR
  exact Polynomial.sum_monomial_index a _ (by simp)

lemma shiftedGaussianR_eval {ι:Type*} (q:ℕ) (v:ι→ℝ) (F:Polynomial (MvPolynomial ι ℝ)) :
    MvPolynomial.eval v (shiftedGaussianR q F)=shiftedGaussianR q (Polynomial.map (MvPolynomial.eval v) F) := by
  induction F using Polynomial.induction_on' with
  | add F G ihF ihG =>
    simp only [shiftedGaussianR_add,map_add,Polynomial.map_add,ihF,ihG]
  | monomial n a =>
    rw [Polynomial.map_monomial,shiftedGaussianR_monomial,shiftedGaussianR_monomial,map_mul]
    congr 1
    simp

abbrev GaussianJetRing (N:ℕ) := MvPolynomial (Fin (N+1)×Bool) ℝ

def gaussianJetLog (N n:ℕ) : Polynomial (GaussianJetRing N) :=
  if hn:n ≤ N then
    if n=0 then 0 else
      Polynomial.monomial (n+2) (MvPolynomial.X (⟨n,by omega⟩,false))+
      Polynomial.monomial n (MvPolynomial.X (⟨n,by omega⟩,true))
  else 0

def gaussianJetExp (N:ℕ) : Polynomial (GaussianJetRing N) :=
  ∑ j∈Finset.range (N+1), Polynomial.C (MvPolynomial.C ((j.factorial:ℝ)⁻¹))*
    PowerSeries.coeff N ((PowerSeries.mk (gaussianJetLog N))^j)

def gaussianJetPolynomial (N q:ℕ) : GaussianJetRing N := shiftedGaussianR q (gaussianJetExp N)

def gaussianJetValues (N:ℕ) (a b:ℕ→ℝ) : Fin (N+1)×Bool → ℝ :=
  fun i => if i.2 then b i.1.val else a i.1.val

def twoMonomialLog (a b:ℕ→ℝ) (n:ℕ) : Polynomial ℝ :=
  if n=0 then 0 else Polynomial.monomial (n+2) (a n)+Polynomial.monomial n (b n)

lemma gaussianJetLog_eval (N n:ℕ) (hn:n ≤ N) (a b:ℕ→ℝ) :
    Polynomial.map (MvPolynomial.eval (gaussianJetValues N a b)) (gaussianJetLog N n)=twoMonomialLog a b n := by
  by_cases h0:n=0
  · subst n
    simp [gaussianJetLog,twoMonomialLog]
  · simp [gaussianJetLog,hn,h0,twoMonomialLog,gaussianJetValues]

lemma gaussianJetPolynomial_eval (N q:ℕ) (a b:ℕ→ℝ) :
    MvPolynomial.eval (gaussianJetValues N a b) (gaussianJetPolynomial N q)=
      shiftedGaussianR q (∑ j∈Finset.range (N+1), Polynomial.C ((j.factorial:ℝ)⁻¹)*
        PowerSeries.coeff N ((PowerSeries.mk (twoMonomialLog a b))^j)) := by
  let φ := MvPolynomial.eval (gaussianJetValues N a b)
  have hj : ∀ n ≤ N, PowerSeries.coeff n (PowerSeries.map (Polynomial.mapRingHom φ) (PowerSeries.mk (gaussianJetLog N)))=
      PowerSeries.coeff n (PowerSeries.mk (twoMonomialLog a b)) := by
    intro n hn
    simpa only [PowerSeries.coeff_map,PowerSeries.coeff_mk,Polynomial.coe_mapRingHom,φ] using gaussianJetLog_eval N n hn a b
  rw [gaussianJetPolynomial,shiftedGaussianR_eval]
  congr 1
  simp only [gaussianJetExp,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C]
  apply Finset.sum_congr rfl
  intro j hjj
  congr 1
  · simp
  · have he := WP.Analysis.coeff_pow_eq_of_coeff_eq _ _ N hj j N le_rfl
    rw [←map_pow,PowerSeries.coeff_map] at he
    exact he
end WP.HigherOrder.V5
