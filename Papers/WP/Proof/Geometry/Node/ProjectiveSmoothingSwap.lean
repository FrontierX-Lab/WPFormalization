import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingXChart
import Papers.WP.Proof.Geometry.Node.SplitGradedProjImmersion

/-! Genuine exchange of X and Y in the fixed homogeneous smoothing quotient.
It fixes the B coefficients and Z, preserving XY-TZ². -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothing
open MvPolynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.ProjectiveSmoothing
variable (K : Type*) [CommRing K]

def ambientSwap : Ambient K →ₐ[Base K] Ambient K :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1)

theorem ambientSwap_twice (p : Ambient K) : ambientSwap K (ambientSwap K p) = p := by
  have h : (ambientSwap K).comp (ambientSwap K) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ambientSwap, Equiv.swap_apply_self]
  exact AlgHom.congr_fun h p

theorem ambientSwap_equation : ambientSwap K (equation K) = equation K := by
  simp [ambientSwap, equation,
    show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, mul_comm]

def quotientSwap : CoordinateRing K →ₐ[Base K] CoordinateRing K :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ (Base K) (equationIdeal K)).comp (ambientSwap K)) (by
      change equationIdeal K ≤ RingHom.ker
        (((Ideal.Quotient.mkₐ (Base K) (equationIdeal K)).comp (ambientSwap K)).toRingHom)
      rw [equationIdeal, Ideal.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      change Ideal.Quotient.mk (equationIdeal K) (ambientSwap K (equation K)) = 0
      rw [ambientSwap_equation]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

@[simp] theorem quotientSwap_variable (i : Fin 3) :
    quotientSwap K (variableClass K i) = variableClass K (Equiv.swap (0 : Fin 3) 1 i) := by
  change Ideal.Quotient.mk (equationIdeal K) (ambientSwap K (MvPolynomial.X i)) = _
  simp [ambientSwap, variableClass]

theorem quotientSwap_twice (a : CoordinateRing K) : quotientSwap K (quotientSwap K a) = a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk (equationIdeal K) (ambientSwap K (ambientSwap K p)) = _
  rw [ambientSwap_twice]

def swapGraded : grading K →+*ᵍ grading K where
  __ := (quotientSwap K).toRingHom
  map_mem {_n} {_a} ha := by
    obtain ⟨p, hp, hpa⟩ := ha
    change Ideal.Quotient.mk (equationIdeal K) p = _ at hpa
    subst hpa
    exact ⟨ambientSwap K p, hp.rename_isHomogeneous, rfl⟩

theorem swapGraded_twice (a : CoordinateRing K) : swapGraded K (swapGraded K a) = a :=
  quotientSwap_twice K a

theorem swap_relevant : HomogeneousIdeal.irrelevant (grading K) ≤
    (HomogeneousIdeal.irrelevant (grading K)).map (swapGraded K) :=
  SplitGradedProj.relevant _ _ (swapGraded_twice K)

def swapMorphism : totalScheme K ⟶ totalScheme K := Proj.map (swapGraded K) (swap_relevant K)

set_option backward.isDefEq.respectTransparency false in
theorem swapMorphism_twice : swapMorphism K ≫ swapMorphism K = 𝟙 _ := by
  have h : (swapGraded K).comp (swapGraded K) = GradedRingHom.id (grading K) := by
    apply GradedRingHom.ext
    intro a
    exact swapGraded_twice K a
  rw [swapMorphism, ← Proj.map_comp]
  simpa only [h] using (Proj.map_id (𝒜 := grading K))

def swapIso : totalScheme K ≅ totalScheme K :=
  ⟨swapMorphism K, swapMorphism K, swapMorphism_twice K, swapMorphism_twice K⟩

def yChart : (totalScheme K).Opens := Proj.basicOpen (grading K) (variableClass K 1)
abbrev YChartRing := HomogeneousLocalization.Away (grading K) (variableClass K 1)

def yToXChart : YChartRing K →+* XChartRing K :=
  HomogeneousLocalization.map (swapGraded K) (by
    rintro a ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp only [map_pow]
    change variableClass K 0 ^ n = (swapGraded K (variableClass K 1)) ^ n
    rw [show swapGraded K (variableClass K 1) = variableClass K 0 from
      quotientSwap_variable K 1])

def xToYChart : XChartRing K →+* YChartRing K :=
  HomogeneousLocalization.map (swapGraded K) (by
    rintro a ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp only [map_pow]
    change variableClass K 1 ^ n = (swapGraded K (variableClass K 0)) ^ n
    rw [show swapGraded K (variableClass K 0) = variableClass K 1 from
      quotientSwap_variable K 0])

theorem yToX_xToY (a : XChartRing K) : yToXChart K (xToYChart K a) = a := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective a
  apply HomogeneousLocalization.val_injective
  change Localization.mk (swapGraded K (swapGraded K c.num))
    ⟨swapGraded K (swapGraded K c.den), _⟩ = _
  simp only [swapGraded_twice]
  rfl

theorem xToY_yToX (a : YChartRing K) : xToYChart K (yToXChart K a) = a := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective a
  apply HomogeneousLocalization.val_injective
  change Localization.mk (swapGraded K (swapGraded K c.num))
    ⟨swapGraded K (swapGraded K c.den), _⟩ = _
  simp only [swapGraded_twice]
  rfl

def yXChartEquiv : YChartRing K ≃+* XChartRing K where
  __ := yToXChart K
  invFun := xToYChart K
  left_inv := xToY_yToX K
  right_inv := yToX_xToY K

end WP.Geometry.ProjectiveSmoothing
