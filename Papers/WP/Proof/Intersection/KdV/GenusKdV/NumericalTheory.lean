import Papers.WP.Proof.Intersection.KdV.GenusKdV.FullDVV
import Papers.WP.Proof.Intersection.KdV.GenusStringDilaton
import Papers.WP.Proof.Intersection.Uniqueness

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- A numerical psi theory constructed from the actual commuting Lenard flows
and normalized tau potential. All original fields are theorems proved of this
one object. This is not a construction of Deligne–Mumford intersection classes. -/
def topologicalPsiTheory : WP.PsiTheory where
  psi := tauPsi
  vanish := tauPsi_vanish
  symmetry := tauPsi_symmetry
  base₀ := tauPsi_base_zero
  base₁ := tauPsi_base_one
  string := tauPsi_string
  dilaton := tauPsi_dilaton
  dvv := tauPsi_dvv

@[simp] theorem topologicalPsiTheory_psi (g : ℕ) (L : List ℤ) :
    topologicalPsiTheory.psi g L=tauPsi g L := rfl

/-- Every numerical theory with the original laws equals the constructed tau
coefficients, with no existence or compatibility assumption added. -/
theorem psi_eq_tauPsi (P : WP.PsiTheory) (g : ℕ) (L : List ℤ) :
    P.psi g L=tauPsi g L := WP.psi_unique P topologicalPsiTheory g L

theorem numericalPsiTheory_nonempty : Nonempty WP.PsiTheory := ⟨topologicalPsiTheory⟩

end WP.Analysis.DifferentialPolynomials
