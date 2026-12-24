import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedComplement
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Ideal.GoingUp

/-! Dimension one of the actual projective short Weierstrass cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Order Polynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

private theorem ringKrullDim_le_of_integral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
  intro p q hpq
  have : p.asIdeal.IsPrime := p.isPrime
  exact Ideal.IsIntegral.under_lt_under (R := R) hpq

variable (K : Type) [Field K] (A B : K)

private theorem zChart_ringDimension_le : ringKrullDim (chartRing K A B 2) ≤ 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (zChartEquiv K A B)]
  let : Module.Finite (Polynomial K) (zChartAlgebra A B) :=
    Module.Finite.of_basis (zChartAlgebra_basis A B)
  exact (ringKrullDim_le_of_integral (Polynomial K) (zChartAlgebra A B)).trans_eq
    (IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial K) (Polynomial.not_isField K))

private theorem yChart_ringDimension_le : ringKrullDim (chartRing K A B 1) ≤ 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (yChartEquiv K A B)]
  let : Module.Finite (Polynomial K) (yChartAlgebra A B) :=
    Module.Finite.of_basis (yChartAlgebra_basis A B)
  exact (ringKrullDim_le_of_integral (Polynomial K) (yChartAlgebra A B)).trans_eq
    (IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial K) (Polynomial.not_isField K))

private theorem schemeTopologicalDimension_eq_order (T : Scheme) :
    topologicalKrullDim T = krullDim T :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T))

private local instance chartIsOpenImmersion (i : Fin 3) :
    IsOpenImmersion (intoCurve K A B i) := by
  unfold intoCurve
  infer_instance

private theorem chart_opensRange (i : Fin 3) :
    (intoCurve K A B i).opensRange = chartOpen K A B i :=
  Proj.opensRange_awayι (grading K A B) (variableClass K A B i)
    (variableClass_degree_one K A B i) Nat.zero_lt_one

private theorem chart_coheight_le (i : Fin 3) (p : Spec (CommRingCat.of (chartRing K A B i)))
    (hd : ringKrullDim (chartRing K A B i) ≤ 1) :
    (↑(Order.coheight (intoCurve K A B i p)) : WithBot ℕ∞) ≤ 1 := by
  rw [coheight_eq_of_isOpenImmersion (intoCurve K A B i)]
  apply (Order.coheight_le_krullDim p).trans
  rw [← schemeTopologicalDimension_eq_order]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := chartRing K A B i)).trans_le hd

private theorem zChart_ringDimension_one_le : 1 ≤ ringKrullDim (chartRing K A B 2) := by
  rw [ringKrullDim_eq_of_ringEquiv (zChartEquiv K A B)]
  let : IsDomain (zChartAlgebra A B) := zChartAlgebra_isDomain K A B
  let : Module.Finite (Polynomial K) (zChartAlgebra A B) :=
    Module.Finite.of_basis (zChartAlgebra_basis A B)
  have hNat : (zChartPolynomial A B).natDegree = 2 := by
    unfold zChartPolynomial
    exact natDegree_X_pow_sub_C
  have hPos : 0 < (zChartPolynomial A B).degree := by
    rw [Polynomial.degree_eq_natDegree (zChartPolynomial_monic A B).ne_zero, hNat]
    decide
  have hInj : Function.Injective (algebraMap (Polynomial K) (zChartAlgebra A B)) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos (zChartPolynomial_monic A B) hPos
  have hNot : ¬ IsField (zChartAlgebra A B) :=
    fun h => Polynomial.not_isField K
      ((Algebra.IsIntegral.isField_iff_isField hInj).mpr h)
  obtain ⟨m, hm, hm'⟩ := Ring.exists_maximal_of_not_isField hNot
  apply Order.one_le_krullDim_iff.mpr
  refine ⟨⊥, ⟨m, hm'.isPrime⟩, ?_⟩
  change (⊥ : Ideal (zChartAlgebra A B)) < m
  exact bot_lt_iff_ne_bot.mpr hm

/-- The actual short cubic has dimension one for every coefficient field. -/
theorem projectiveCurve_dimension :
    topologicalKrullDim (projectiveCurve K A B) = 1 := by
  rw [schemeTopologicalDimension_eq_order, Order.krullDim_eq_iSup_coheight]
  apply le_antisymm
  · apply iSup_le
    intro p
    have hp : p ∈ chartOpen K A B 1 ⊔ chartOpen K A B 2 := by
      rw [markAndAffineCharts_cover]
      trivial
    change p ∈ chartOpen K A B 1 ∨ p ∈ chartOpen K A B 2 at hp
    rcases hp with hy | hz
    · rw [← chart_opensRange K A B] at hy
      obtain ⟨q, rfl⟩ := hy
      exact chart_coheight_le K A B 1 q (yChart_ringDimension_le K A B)
    · rw [← chart_opensRange K A B] at hz
      obtain ⟨q, rfl⟩ := hz
      exact chart_coheight_le K A B 2 q (zChart_ringDimension_le K A B)
  · let Z := Spec (CommRingCat.of (chartRing K A B 2))
    have hDim : krullDim Z = ringKrullDim (chartRing K A B 2) :=
      (schemeTopologicalDimension_eq_order Z).symm.trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := chartRing K A B 2))
    apply (zChart_ringDimension_one_le K A B).trans
    rw [← hDim, Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro p
    rw [← coheight_eq_of_isOpenImmersion (intoCurve K A B 2) (x := p)]
    exact le_iSup (fun q => (↑(Order.coheight q) : WithBot ℕ∞)) (intoCurve K A B 2 p)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
