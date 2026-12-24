import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergCriticalWronskian
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergBoundaryReadout
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ScatteringJacobiFormula

/-! The exact original Maaß–Selberg column pair adds to the scattering
determinant derivative with the literal oscillatory boundary term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory
open scoped ComplexConjugate Topology Matrix

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

def incomingCoefficient {n : ℕ} (i j : Fin n) : ℝ := if i=j then 1 else 0

def maassSelbergColumnBoundary {n : ℕ} (Φ : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (s t : ℂ) (T : ℝ) (i j : Fin n) : ℂ :=
  let a : ℂ := incomingCoefficient i j
  let M := maassSelbergHeightWaves s a (Φ s i j) T
  let N := maassSelbergHeightWaves t a (Φ t i j) T
  let M₁ := maassSelbergHeightWavesDerivative s a (Φ s i j) T
  let N₁ := maassSelbergHeightWavesDerivative t a (Φ t i j) T
  conj N*M₁-conj N₁*M

private theorem sum_maassSelbergColumnBoundary {n : ℕ} (Φ : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (s t : ℂ) (T : ℝ) (hT : 0<T) (ht : conj t=1-t) :
    let L : ℂ := Real.log T
    (∑ j,∑ i,maassSelbergColumnBoundary Φ s t T i j) =
      (s+t-1)*(n:ℂ)*Complex.exp ((s-t)*L)+
      (1-s-t)*(((Φ t)ᴴ*Φ s).trace)*Complex.exp ((t-s)*L)+
      (s-t)*conj ((Φ t).trace)*Complex.exp ((s+t-1)*L)+
      (t-s)*((Φ s).trace)*Complex.exp ((1-s-t)*L) := by
  intro L
  let e₁ := (s+t-1)*Complex.exp ((s-t)*L)
  let e₂ := (1-s-t)*Complex.exp ((t-s)*L)
  let e₃ := (s-t)*Complex.exp ((s+t-1)*L)
  let e₄ := (t-s)*Complex.exp ((1-s-t)*L)
  have hRow (i j : Fin n) : maassSelbergColumnBoundary Φ s t T i j =
      e₁*(incomingCoefficient i j : ℂ)^2+
      e₂*(conj (Φ t i j)*Φ s i j)+
      e₃*(conj (Φ t i j)*(incomingCoefficient i j : ℂ))+
      e₄*((incomingCoefficient i j : ℂ)*Φ s i j) := by
    unfold maassSelbergColumnBoundary
    rw [maass_selberg_critical_cusp_boundary s t (Φ s i j) (Φ t i j)
      (incomingCoefficient i j) hT ht]
    dsimp [e₁,e₂,e₃,e₄,L]
    ring
  have hA (j : Fin n) : (∑ i : Fin n,(incomingCoefficient i j:ℂ)^2)=1 := by
    classical
    simp [incomingCoefficient,apply_ite Complex.ofReal,Finset.sum_ite_eq']
  have hC (j : Fin n) : (∑ i : Fin n,conj (Φ t i j)*(incomingCoefficient i j:ℂ))=conj (Φ t j j) := by
    classical
    simp [incomingCoefficient,apply_ite Complex.ofReal,mul_ite,Finset.sum_ite_eq']
  have hD (j : Fin n) : (∑ i : Fin n,(incomingCoefficient i j:ℂ)*Φ s i j)=Φ s j j := by
    classical
    simp [incomingCoefficient,apply_ite Complex.ofReal,ite_mul,Finset.sum_ite_eq']
  have hB (j : Fin n) : (∑ i : Fin n,conj (Φ t i j)*Φ s i j)=((Φ t)ᴴ*Φ s) j j := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  have hOne : (∑ j : Fin n,(1:ℂ))=n := by simp
  simp only [hRow,Finset.sum_add_distrib,← Finset.mul_sum,hA,hB,hC,hD,hOne,← map_sum]
  change e₁*(n:ℂ)+e₂*(((Φ t)ᴴ*Φ s).trace)+e₃*conj ((Φ t).trace)+e₄*((Φ s).trace)=_
  dsimp [e₁,e₂,e₃,e₄]
  ring

/-- The smooth-pairing seam subtraction is precisely the log derivative of
the determinant of the same actual scattering matrix. -/
theorem maass_selberg_critical_trace_from_column_pairs
    {n : ℕ} (Φ : ℂ→Matrix (Fin n) (Fin n) ℂ) (Q : Fin n→ℂ→ℂ)
    (t : ℂ) (T : ℝ) (hT : 0<T) (ht : conj t=1-t) (ht₀ : 2*t-1≠0)
    (hU : (Φ t)ᴴ*Φ t=1) (hInv : (Φ t).det≠0)
    (hD : ∀ i j, DifferentiableAt ℂ (fun s => Φ s i j) t)
    (hQ : ∀ j, ContinuousAt (Q j) t)
    (hPairs : ∀ j, ∀ᶠ s in 𝓝[≠] t,
      (s*(1-s)-t*(1-t))*Q j s=-(∑ i,maassSelbergColumnBoundary Φ s t T i j)) :
    (∑ j,Q j t)=2*(n:ℂ)*(Real.log T:ℂ)-
      deriv (fun s => (Φ s).det) t/(Φ t).det+
      (conj ((Φ t).trace)*Complex.exp ((2*t-1)*(Real.log T:ℂ))-
        ((Φ t).trace)*Complex.exp ((1-2*t)*(Real.log T:ℂ)))/(2*t-1) := by
  classical
  let L : ℂ := Real.log T
  let D : Matrix (Fin n) (Fin n) ℂ := fun i j => deriv (fun s => Φ s i j) t
  let A (s : ℂ) := ((Φ t)ᴴ*Φ s).trace
  let C (s : ℂ) := (Φ s).trace
  let V (s : ℂ) := ∑ j,Q j s
  have hA₀ : A t=n := by simp [A,hU,Matrix.trace]
  have hLD (i j) : HasDerivAt (fun s => Φ s i j) (D i j) t := (hD i j).hasDerivAt
  have hA : HasDerivAt A (((Φ t)ᴴ*D).trace) t := by
    simp only [A,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => (hLD i j).const_mul _
  have hC : HasDerivAt C D.trace t := by
    simp only [C,Matrix.trace,Matrix.diag]
    exact HasDerivAt.fun_sum fun i _ => hLD i i
  have hInvEq : (Φ t)⁻¹=(Φ t)ᴴ := by
    have hP := Matrix.mul_nonsing_inv (Φ t) (isUnit_iff_ne_zero.mpr hInv)
    calc
      (Φ t)⁻¹=1*(Φ t)⁻¹ := (one_mul _).symm
      _ = (Φ t)ᴴ := by rw [←hU,mul_assoc,hP,mul_one]
  have hJac := scattering_determinant_log_derivative_eq_trace Φ t D hInv hLD
  rw [hInvEq] at hJac
  have hV : ContinuousAt V t := tendsto_finsetSum Finset.univ fun j _ => (hQ j).tendsto
  have hG := maass_selberg_diagonal_trace_readout V t L n (conj (C t)) A C
    (((Φ t)ᴴ*D).trace) D.trace ht₀ hV hA hC hA₀
  rw [←hJac] at hG
  refine hG ?_
  filter_upwards [eventually_all.mpr hPairs] with s hs
  calc
    _ = ∑ j,(s*(1-s)-t*(1-t))*Q j s := by
      change (_ : ℂ)*(∑ j,Q j s)=_
      exact Finset.mul_sum ..
    _ = -(∑ j,∑ i,maassSelbergColumnBoundary Φ s t T i j) := by
      simp_rw [hs,Finset.sum_neg_distrib]
    _ = _ := congrArg Neg.neg (sum_maassSelbergColumnBoundary Φ s t T hT ht)

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
