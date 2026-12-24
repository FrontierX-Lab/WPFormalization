import Papers.WP.Proof.Combinatorics.V5GraphLabels.PowerBalance
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralIdentification
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.SingleMajorant

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.GraphLabels
open WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

def carrierVolumeProduct (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {c : ℕ} (h a k : Fin c → ℕ) (R : ∀ i, Fin (k i) → ℝ) : ℝ :=
  ∏ i, wpVolume G (h i) (a i+k i) (extendBoundaryLengths (a i+k i) (R i))

def normalizedCarrierVolumeProduct (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {c : ℕ} (h a k : Fin c → ℕ) (R : ∀ i, Fin (k i) → ℝ) : ℝ :=
  ∏ i, wpVolume G (h i) (a i+k i) (extendBoundaryLengths (a i+k i) (R i)) /
    (2*Real.pi^2)^(dimension (h i) (a i+k i))

def exteriorVolumeProduct (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (a p m : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) : ℝ :=
  ∏ i, wpVolume G (a i) (p i+m i) (extendBoundaryLengths (p i+m i) (L i))

/-- Actual finite WP volume product with the literal inherited/exterior
cusp multinomial, before slot symmetry and physical twist integration.
No orbital or individual-class integration identity is asserted by this definition. -/
def labeledGraphTerm (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) {b c : ℕ} (a p m : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (h ac kc : Fin c → ℕ) (R : ∀ i, Fin (kc i) → ℝ) : ℝ :=
  carrierVolumeProduct P G h ac kc R * (n.factorial : ℝ) * exteriorVolumeProduct P G a p m L /
    ((∏ i, ((ac i).factorial : ℝ))*(∏ i, ((m i).factorial : ℝ))*cuspVolume G g n)

theorem carrier_normalized_product_exact (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {c : ℕ} (h a k : Fin c → ℕ) (R : ∀ i, Fin (k i) → ℝ) :
    normalizedCarrierVolumeProduct P G h a k R = carrierVolumeProduct P G h a k R /
      (∏ i, (2*Real.pi^2)^(dimension (h i) (a i+k i))) := by
  simp only [normalizedCarrierVolumeProduct,carrierVolumeProduct,Finset.prod_div_distrib]

theorem exterior_coefficient_product_exact (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (a p m : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (hs : ∀ i, Stable (a i) (p i+m i)) :
    (∏ i, boundaryCoefficient P G (a i) (p i) (L i) (m i)) = exteriorVolumeProduct P G a p m L /
      ((∏ i, (2*Real.pi^2)^(dimension (a i) (p i+m i)))*(∏ i, ((m i).factorial : ℝ))) := by
  have ht (i : Fin b) : boundaryCoefficient P G (a i) (p i) (L i) (m i) =
      wpVolume G (a i) (p i+m i) (extendBoundaryLengths (p i+m i) (L i)) /
        ((2*Real.pi^2)^(dimension (a i) (p i+m i))*((m i).factorial : ℝ)) := by
    rw [boundaryCoefficient,ite_eq_left (hs i)]
  simp_rw [ht]
  simp only [Finset.prod_div_distrib,Finset.prod_mul_distrib,exteriorVolumeProduct]

/-- Exact source n*P^(sigma-k)/prod(a0_j!) prefactor for ACTUAL WP
component volumes. Every power and factorial is derived from the source
Euler/slot/cusp equations; it is not a supplied integration/result field. -/
theorem actual_labeled_term_normalization (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k sigma b c : ℕ) (a p m : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (h ac kc : Fin c → ℕ) (R : ∀ i, Fin (kc i) → ℝ)
    (hn : 1 ≤ n) (hParent : Stable g n)
    (hOutside : ∀ i, Stable (a i) (p i+m i))
    (hCarrier : ∀ i, Stable (h i) (ac i+kc i))
    (hEuler : (∑ i, (a i : ℤ))+(∑ i, (h i : ℤ))+
      (k : ℤ)-(sigma : ℤ)+1=(g : ℤ)+(b : ℤ)+(c : ℤ))
    (hSlots : (∑ i, (p i : ℤ))=(k : ℤ)-2*(sigma : ℤ))
    (hCarrierSlots : (∑ i, (kc i : ℤ))=(k : ℤ))
    (hCusps : (∑ i, (m i : ℤ))+(∑ i, (ac i : ℤ))=(n : ℤ)) :
    labeledGraphTerm P G g n a p m L h ac kc R =
      ((n : ℝ)*(2*Real.pi^2)^((sigma : ℤ)-(k : ℤ))/(∏ i, ((ac i).factorial : ℝ))) *
        normalizedCarrierVolumeProduct P G h ac kc R *
          ((∏ i, boundaryCoefficient P G (a i) (p i) (L i) (m i)) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  let Q : ℝ := 2*Real.pi^2
  let po : ℝ := ∏ i, Q^(dimension (a i) (p i+m i))
  let pc : ℝ := ∏ i, Q^(dimension (h i) (ac i+kc i))
  let pp : ℝ := Q^(dimension g n)
  have hQ : Q ≠ 0 := by dsimp [Q]; positivity
  have hpo : po ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hQ)
  have hpc : pc ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hQ)
  have hpp : pp ≠ 0 := pow_ne_zero _ hQ
  have hcf : (∏ i, ((ac i).factorial : ℝ)) ≠ 0 := by positivity
  have hmf : (∏ i, ((m i).factorial : ℝ)) ≠ 0 := by positivity
  have hnf : ((n-1).factorial : ℝ) ≠ 0 := by positivity
  have hcv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hdim := graph_dimension_balance g n k sigma b c a p m h ac kc hParent hOutside hCarrier
    hEuler hSlots hCarrierSlots hCusps
  have hpow : po*pc=pp*Q^((sigma : ℤ)-(k : ℤ)) :=
    component_power_balance Q hQ _ _ _ _ hdim
  have hfac : (n.factorial : ℝ) = (n : ℝ)*((n-1).factorial : ℝ) := by
    have he : n=n-1+1 := by omega
    conv_lhs => rw [he,Nat.factorial_succ]
    rw [Nat.cast_mul]
    congr 1
    exact_mod_cast he.symm
  rw [labeledGraphTerm,carrier_normalized_product_exact,exterior_coefficient_product_exact P G a p m L hOutside,
    parent_coefficient_geometric P G g n hn hParent]
  change _ = ((n : ℝ)*Q^((sigma : ℤ)-(k : ℤ))/(∏ i, ((ac i).factorial : ℝ))) *
    (carrierVolumeProduct P G h ac kc R/pc)*
      ((exteriorVolumeProduct P G a p m L/(po*(∏ i, ((m i).factorial : ℝ)))) /
        (cuspVolume G g n/(pp*((n-1).factorial : ℝ))))
  rw [hfac]
  field_simp [hcf,hmf,hnf,hcv.ne',hpo,hpc,hpp]
  linear_combination (carrierVolumeProduct P G h ac kc R * exteriorVolumeProduct P G a p m L) * hpow

end WP.V5.Stage1.GraphLabels
