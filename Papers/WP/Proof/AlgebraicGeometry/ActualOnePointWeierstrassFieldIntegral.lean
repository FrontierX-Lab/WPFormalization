import Lean.Elab.Tactic.Omega
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedAffineOverlap

/-! Integrality transfers from the actual finite chart to the entire short cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace Polynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (K : Type) [Field K] (A B : K)

theorem zChartEquiv_coordinate (i : Fin 3) :
    zChartEquiv K A B (chartCoordinate K A B 2 i) =
      (![AdjoinRoot.of (zChartPolynomial A B) Polynomial.X, AdjoinRoot.root (zChartPolynomial A B),
        1] : Fin 3 → zChartAlgebra A B) i := by
  unfold zChartEquiv chartPresentation
  rw [RingEquiv.ofRingHom_apply, chartDehomogenize_coordinate]
  rfl

theorem yChartEquiv_coordinate (i : Fin 3) :
    yChartEquiv K A B (chartCoordinate K A B 1 i) =
      (![AdjoinRoot.root (yChartPolynomial A B), 1, AdjoinRoot.of (yChartPolynomial A B) Polynomial.X] :
        Fin 3 → yChartAlgebra A B) i :=
  yChartEquiv_evaluate_coordinate K A B i

private theorem yChartCoordinateZ_regular : chartCoordinate K A B 1 2 ∈ nonZeroDivisors (chartRing K A B 1) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  let e := yChartEquiv K A B
  let basis := yChartAlgebra_basis A B
  have h : (Polynomial.X : Polynomial K) • e a = 0 := by
    have h := congrArg e ha
    rw [map_mul, map_zero, yChartEquiv_coordinate] at h
    change e a * AdjoinRoot.of (yChartPolynomial A B) Polynomial.X = 0 at h
    rw [Algebra.smul_def, mul_comm]
    exact h
  apply e.injective
  rw [map_zero]
  apply basis.repr.injective
  apply Finsupp.ext
  intro i
  rw [map_zero, Finsupp.zero_apply]
  have hi := congrArg (fun a₀ => basis.repr a₀ i) h
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left Polynomial.X_ne_zero

private theorem zChartCoordinateY_ne_zero : chartCoordinate K A B 2 1 ≠ 0 := by
  intro h
  have hy := congrArg (zChartEquiv K A B) h
  rw [map_zero, zChartEquiv_coordinate] at hy
  change AdjoinRoot.mk (zChartPolynomial A B) Polynomial.X = 0 at hy
  have hDegree := natDegree_le_of_dvd ((AdjoinRoot.mk_eq_zero (f := zChartPolynomial A B)).mp hy)
    (Polynomial.X_ne_zero (R := Polynomial K))
  rw [zChartPolynomial, natDegree_X_pow_sub_C, natDegree_X] at hDegree
  omega

private theorem markIntoAffineOverlap_injective : Function.Injective (markIntoAffineOverlap K A B) := by
  let : Algebra (chartRing K A B 1) (markAffineOverlapRing K A B) := (markIntoAffineOverlap K A B).toAlgebra
  have hLocal := Away.isLocalization_mul (variableClass_degree_one K A B 1)
    (variableClass_degree_one K A B 2) (x := markAffineOverlapElement K A B) rfl Nat.one_ne_zero
  simp only [Away.isLocalizationElem, pow_one] at hLocal
  let : IsLocalization.Away (chartCoordinate K A B 1 2) (markAffineOverlapRing K A B) := hLocal
  have powers_regular : Submonoid.powers (chartCoordinate K A B 1 2) ≤
      nonZeroDivisors (chartRing K A B 1) := by
    intro a ha
    obtain ⟨n,rfl⟩ := ha
    exact pow_mem (yChartCoordinateZ_regular K A B) n
  exact IsLocalization.injective (markAffineOverlapRing K A B) powers_regular

theorem integralOverlapRing_of_zChart [IsDomain (chartRing K A B 2)] :
    IsDomain (markAffineOverlapRing K A B) := by
  let : Algebra (chartRing K A B 2) (markAffineOverlapRing K A B) := (affineIntoMarkOverlap K A B).toAlgebra
  have hLocal := Away.isLocalization_mul (variableClass_degree_one K A B 2)
    (variableClass_degree_one K A B 1) (x := markAffineOverlapElement K A B) (mul_comm _ _) Nat.one_ne_zero
  simp only [Away.isLocalizationElem, pow_one] at hLocal
  let : IsLocalization.Away (chartCoordinate K A B 2 1) (markAffineOverlapRing K A B) := hLocal
  exact IsLocalization.Away.isDomain _ (zChartCoordinateY_ne_zero K A B)

/-- The actual marked chart is a domain through its common open with the affine chart. -/
theorem markedChart_isDomain_of_zChart [IsDomain (chartRing K A B 2)] :
    IsDomain (chartRing K A B 1) := by
  let : IsDomain (markAffineOverlapRing K A B) := integralOverlapRing_of_zChart K A B
  exact Function.Injective.isDomain (markIntoAffineOverlap K A B) (markIntoAffineOverlap_injective K A B)

set_option maxHeartbeats 1450000 in
/-- The original finite chart is a domain, and its nonempty overlap intersects
the actual marked chart densely. Together the two charts make the Proj integral. -/
theorem projectiveCurve_isIntegral_of_zChart [IsDomain (chartRing K A B 2)] :
    IsIntegral (projectiveCurve K A B) := by
  let T := projectiveCurve K A B
  let U := chartOpen K A B 1
  let V := chartOpen K A B 2
  let : IsDomain (markAffineOverlapRing K A B) := integralOverlapRing_of_zChart K A B
  let : IsDomain (chartRing K A B 1) := markedChart_isDomain_of_zChart K A B
  let eU := Proj.basicOpenIsoSpec (grading K A B) (variableClass K A B 1)
    (variableClass_degree_one K A B 1) Nat.zero_lt_one
  let eV := Proj.basicOpenIsoSpec (grading K A B) (variableClass K A B 2)
    (variableClass_degree_one K A B 2) Nat.zero_lt_one
  let : IsIntegral U.toScheme := IsIntegral.of_isIso eU.inv
  let : IsIntegral V.toScheme := IsIntegral.of_isIso eV.inv
  let F : Spec (CommRingCat.of (markAffineOverlapRing K A B)) ⟶ T :=
    Proj.awayι (grading K A B) (markAffineOverlapElement K A B)
      (SetLike.mul_mem_graded (variableClass_degree_one K A B 1) (variableClass_degree_one K A B 2))
      (show 0 < (1 : ℕ) + 1 from by decide)
  have hRange : F.opensRange = U ⊓ V := by
    rw [Proj.opensRange_awayι]
    exact Proj.basicOpen_mul _ _ _
  have hOverlap : ((U : Set T) ∩ (V : Set T)).Nonempty := by
    let x := genericPoint (Spec (CommRingCat.of (markAffineOverlapRing K A B)))
    have hx : F x ∈ F.opensRange := ⟨x,rfl⟩
    refine ⟨F x, ?_⟩
    change F x ∈ U ⊓ V
    rw [← hRange]
    exact hx
  have hU : IsIrreducible (U : Set T) := by
    apply isIrreducible_iff_irreducibleSpace.mpr
    change IrreducibleSpace U.toScheme
    infer_instance
  have hV : IsIrreducible (V : Set T) := by
    apply isIrreducible_iff_irreducibleSpace.mpr
    change IrreducibleSpace V.toScheme
    infer_instance
  have hUDense : (U : Set T) ⊆ closure (V : Set T) :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen hU.isPreirreducible V.2 hOverlap).trans
      (closure_mono Set.inter_subset_right)
  have hCover : U ⊔ V = ⊤ := markAndAffineCharts_cover K A B
  have hClosure : closure (V : Set T) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    intro x _
    have hx : x ∈ (U : Set T) ∪ (V : Set T) := by
      change x ∈ U ⊔ V
      rw [hCover]
      exact Set.mem_univ x
    rcases hx with hx | hx
    · exact hUDense hx
    · exact subset_closure hx
  let : IrreducibleSpace T := (irreducibleSpace_def T).mpr (by
    change IsIrreducible (Set.univ : Set T)
    rw [← hClosure]
    exact hV.closure)
  let O : Bool → T.Opens := fun b => if b then V else U
  let C := T.openCoverOfIsOpenCover O (by
    change iSup O = ⊤
    simpa [iSup_bool_eq, O, sup_comm] using hCover)
  let : ∀ b : Bool, IsReduced (C.X b) := fun b => by
    cases b
    · change IsReduced U.toScheme
      infer_instance
    · change IsReduced V.toScheme
      infer_instance
  let : IsReduced T := IsReduced.of_openCover T C
  exact isIntegral_of_irreducibleSpace_of_isReduced T

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
