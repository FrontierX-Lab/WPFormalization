import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.CriticalCap

/-! Literal Ω_infinity: divide the original BOTH-term formula by density,
then set x=x_c and Y=y_0. No limit, finiteness, probability or spectral result
is inserted into these definitions. The physical WP I_H is the SAME old one. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
universe u v w
namespace WP.V5.Stage1.OrbitalEndpoint
open WP WP.External WP.V5.Spectral WP.Task2.CoefficientsWindows Set MeasureTheory

def criticalCapWeight (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (L : Fin k→ℝ) : ℝ :=
  (∑j : Fin k,boundaryFactor y₀ (max (L j) 0)*
    ∏i∈Finset.univ.erase j,(planarCapSeries P G (max (L i) 0) xCritical).re)*∏i,L i

def criticalTypeFunctional {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (a k : ℕ) (hs : Stable 0 (a+k))
    (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  (xCritical^((a : ℤ)-1)/((a.factorial : ℝ)*(k.factorial : ℝ)*(2*Real.pi^2)^k))*
    ∫L : Fin k→ℝ,NonsimpleFunctional.normalizedFibre M a k hs L f T*criticalCapWeight P G L

def criticalTypeContribution {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (q : ℕ×ℕ) (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  if hs : Stable 0 (q.1+q.2) ∧ 1≤q.2 then criticalTypeFunctional M q.1 q.2 hs.1 f T else 0

def criticalNonsimpleFunctional {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  ∑'q : ℕ×ℕ,criticalTypeContribution M q f T

def criticalSimpleIntegrand (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (f : ℝ→ℝ) (L : ℝ) : ℝ :=
  L*boundaryFactor y₀ L*(planarCapSeries P G L xCritical).re*
    simpleWaistWeight f L

def criticalSimpleFunctional (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (f : ℝ→ℝ) : ℝ :=
  1/((2*Real.pi^2)*xCritical)*∫L in Ioi (0 : ℝ),criticalSimpleIntegrand P G f L

def criticalOrbitalFunctional {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  criticalSimpleFunctional P G f + criticalNonsimpleFunctional M f T

/-- The endpoint root factor is the original critical Bessel profile. -/
lemma critical_boundary_factor (L : ℝ) :
    boundaryFactor y₀ L=(I₀ (Real.sqrt y₀*L/Real.pi)).re :=
  (boundary_factor_endpoints L).2

lemma criticalCapWeight_eq_source (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (L : Fin k→ℝ) (hL : ∀i,0<L i) :
    criticalCapWeight P G L=
      (∑j : Fin k,boundaryFactor y₀ (L j)*
        ∏i∈Finset.univ.erase j,(planarCapSeries P G (L i) xCritical).re)*∏i,L i := by
  simp only [criticalCapWeight,max_eq_left (hL _).le]

end WP.V5.Stage1.OrbitalEndpoint
