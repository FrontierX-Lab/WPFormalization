import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergRadialForceModel

/-! The physical critical Maaß–Selberg Wronskian is exactly the four
exponential terms in the normalized scattering derivative readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- The four exponentials of a single physical incoming/outgoing pair,
using conjugation at the actual critical parameter. -/
theorem maass_selberg_critical_cusp_boundary
    (s t b d : ℂ) (a : ℝ) {T : ℝ} (hT : 0<T) (ht : conj t=1-t) :
    let L : ℂ := Real.log T
    let M := maassSelbergHeightWaves s (a:ℂ) b T
    let N := maassSelbergHeightWaves t (a:ℂ) d T
    let M₁ := maassSelbergHeightWavesDerivative s (a:ℂ) b T
    let N₁ := maassSelbergHeightWavesDerivative t (a:ℂ) d T
    conj N*M₁-conj N₁*M =
      (s+t-1)*(a:ℂ)^2*Complex.exp ((s-t)*L)+
      (1-s-t)*(conj d*b)*Complex.exp ((t-s)*L)+
      (s-t)*(conj d*(a:ℂ))*Complex.exp ((s+t-1)*L)+
      (t-s)*((a:ℂ)*b)*Complex.exp ((1-s-t)*L) := by
  intro L M N M₁ N₁
  let E (z : ℂ) := Complex.exp (z*L)
  have hZ : (T:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hExp : Complex.exp L=(T:ℂ) := by
    change Complex.exp (Real.log T : ℂ)=_
    rw [←Complex.ofReal_exp,Real.exp_log hT]
  have hConj (z : ℂ) : conj (E z)=E (conj z) := by
    dsimp only [E,L]
    rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal]
  have hConj' : conj (1-t)=t := by rw [map_sub,map_one,ht]; ring
  have hProd (x y : ℂ) : (E x*E y)/(T:ℂ)=E (x+y-1) := by
    change Complex.exp (x*L)*Complex.exp (y*L)/(T:ℂ)=Complex.exp ((x+y-1)*L)
    rw [show (x+y-1)*L=(x*L+y*L)-L by ring,Complex.exp_sub,Complex.exp_add,hExp]
  calc
    _ = (s+t-1)*(a:ℂ)^2*((E (1-t)*E s)/(T:ℂ))+
        (1-s-t)*(conj d*b)*((E t*E (1-s))/(T:ℂ))+
        (s-t)*(conj d*(a:ℂ))*((E t*E s)/(T:ℂ))+
        (t-s)*((a:ℂ)*b)*((E (1-t)*E (1-s))/(T:ℂ)) := by
      change conj ((a:ℂ)*E t+d*E (1-t)) *
          ((a:ℂ)*(s/(T:ℂ)*E s)+b*((1-s)/(T:ℂ)*E (1-s)))-
        conj ((a:ℂ)*(t/(T:ℂ)*E t)+d*((1-t)/(T:ℂ)*E (1-t))) *
          ((a:ℂ)*E s+b*E (1-s)) = _
      simp only [map_add,map_mul,map_div₀,Complex.conj_ofReal,hConj,hConj',ht]
      field_simp [hZ]
      ring
    _ = _ := by
      simp only [hProd]
      rw [show 1-t+s-1=s-t by ring,show t+(1-s)-1=t-s by ring,
        show 1-t+(1-s)-1=1-s-t by ring,show t+s-1=s+t-1 by ring]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
