import Papers.WP.Proof.Coefficients.V5SourceFactorial.GammaPolynomial
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.SourceEuler

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SourceFactorial
open WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- The exact scalar source gluing equations imply every finite range used
by the factorial comparison. This proves the guards; they are not added as
independent estimate assumptions in the fixed-pattern theorem. -/
lemma fixed_graph_range_and_deficit (h₀ k σ u v w c : ℕ) (p : Fin w → ℕ)
    (hc : c = 1 ∨ c = 2) (hw : 1 ≤ w)
    (hslots : (∑ i, p i) + u + 2*v + 2*σ = k)
    (hconnected : u+v+w+c ≤ k-σ+1)
    (g : ℕ)
    (hg : 2*fixedGraphGenusDeficit h₀ k σ (u+v+w) c + 3*w + 2 ≤ g) :
    let d := fixedGraphGenusDeficit h₀ k σ (u+v+w) c
    let H := totalComplexity w (g-d) p
    2 ≤ g ∧ g ≤ H ∧ g ≤ H-w+1 ∧ H-w ≤ 2*g-1 ∧
      (complexity g 1 : ℤ)-(H : ℤ) =
        2*(h₀ : ℤ)+(k : ℤ)-2*(c : ℤ)+1-(u : ℤ) := by
  have hpair : σ ≤ k := by omega
  have hd := connected_genus_deficit_eq h₀ k σ (u+v+w) c hpair hconnected
  let d := fixedGraphGenusDeficit h₀ k σ (u+v+w) c
  let H := totalComplexity w (g-d) p
  change 2 ≤ g ∧ g ≤ H ∧ g ≤ H-w+1 ∧ H-w ≤ 2*g-1 ∧
    (complexity g 1 : ℤ)-(H : ℤ) =
      2*(h₀ : ℤ)+(k : ℤ)-2*(c : ℤ)+1-(u : ℤ)
  have hd' : d+σ+(u+v+w)+c = h₀+k+1 := hd
  have hg' : 2*d+3*w+2 ≤ g := hg
  have hN : g-d+d = g := by omega
  have hH : H+2*w = 2*(g-d) + ∑ i, p i := by
    dsimp only [H,totalComplexity]
    omega
  have hc2 : c ≤ 2 := by omega
  have hparent : complexity g 1+1 = 2*g := by unfold complexity;omega
  omega

end WP.V5.Stage1.SourceFactorial
