import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingZMaps
import Papers.WP.Proof.Geometry.Node.NodeSmoothingScheme

/-! The true Z-chart is the old affine XY parameter family as a B-algebra.
The inverse is proved on homogeneous fractions, and flatness is transported
only on this chart. No global flatness or fibre identification is asserted. -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothing
open Polynomial HomogeneousLocalization NodeAlgebra NodeSmoothing AlgebraicGeometry CategoryTheory
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.NodeBaseChange
variable (K : Type*) [CommRing K]

theorem chartToAffine_groundK (c : K) :
    chartToAffine K (algebraMap K (ChartRing K) c) = algebraMap K K[X][Y] c := by
  rw [IsScalarTower.algebraMap_apply K (Base K) (ChartRing K) c, chartToAffine_ground]
  exact (parameterMap K).commutes c

def chartToAffineK : ChartRing K →ₐ[K] K[X][Y] where
  __ := chartToAffine K
  commutes' := chartToAffine_groundK K

theorem chartToAffine_affineToChart (p : K[X][Y]) :
    chartToAffine K (affineToChart K p) = p := by
  have h : (chartToAffineK K).comp (affineToChart K) = AlgHom.id K _ := by
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro c
        change chartToAffineK K (affineToChart K (algebraMap K K[X][Y] c)) = _
        rw [AlgHom.commutes, AlgHom.commutes]
        rfl
      · change chartToAffine K (affineToChart K (innerX K)) = innerX K
        rw [affineToChart_inner, chartToAffine_coordinate]
        rfl
    · change chartToAffine K (affineToChart K (outerY K)) = outerY K
      rw [affineToChart_outer, chartToAffine_coordinate]
      rfl
  exact AlgHom.congr_fun h p

theorem affineToChart_dehomogeneous_mk (p : Ambient K) :
    affineToChartBase K (dehomogeneous K (Ideal.Quotient.mk (equationIdeal K) p)) =
      MvPolynomial.aeval ![chartCoordinate K 0, chartCoordinate K 1, 1] p := by
  have h : ((affineToChartBase K).comp (dehomogeneous K)).comp
      (Ideal.Quotient.mkₐ (Base K) (equationIdeal K)) =
        MvPolynomial.aeval ![chartCoordinate K 0, chartCoordinate K 1, 1] := by
    apply MvPolynomial.algHom_ext
    intro i
    change affineToChart K (dehomogeneous K (variableClass K i)) = _
    rw [dehomogeneous_variable, MvPolynomial.aeval_X]
    fin_cases i <;> simp
  exact AlgHom.congr_fun h p

/-- Homogeneous scaling is used over the actual coefficient ring B, including T. -/
theorem homogeneous_eval_scale {S : Type*} [CommRing S]
    (f : Base K →+* S) (v : Fin 3 → S) (u : S) {p : Ambient K} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    p.eval₂ f (fun i => u * v i) = u ^ n * p.eval₂ f v := by
  classical
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hn : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  ring

private abbrev ZLocalization := Localization.Away (variableClass K 2)
private def chartValueHom : ChartRing K →+* ZLocalization K := algebraMap _ _
private def zInverse : ZLocalization K :=
  Localization.mk 1 ⟨variableClass K 2, Submonoid.mem_powers _⟩
private def localVariable (i : Fin 3) : ZLocalization K :=
  algebraMap (CoordinateRing K) (ZLocalization K) (variableClass K i)
private def localGround : Base K →+* ZLocalization K :=
  (algebraMap (CoordinateRing K) (ZLocalization K)).comp
    (algebraMap (Base K) (CoordinateRing K))

private theorem chartValue_coordinate (i : Fin 3) :
    chartValueHom K (chartCoordinate K i) = zInverse K * localVariable K i := by
  change Localization.mk (variableClass K i) ⟨variableClass K 2 ^ 1, _⟩ =
    Localization.mk 1 ⟨variableClass K 2, _⟩ * Localization.mk (variableClass K i) 1
  rw [Localization.mk_mul]
  simp

private theorem zInverse_mul_z : zInverse K * localVariable K 2 = 1 := by
  change Localization.mk 1 ⟨variableClass K 2, _⟩ *
    algebraMap (CoordinateRing K) (ZLocalization K) (variableClass K 2) = 1
  rw [Localization.mk_eq_mk']
  exact (mul_comm _ _).trans
    (IsLocalization.Away.mul_invSelf (S := ZLocalization K) (variableClass K 2))

private theorem chartValue_ground (p : Base K) :
    chartValueHom K (algebraMap (Base K) (ChartRing K) p) = localGround K p := by
  change Localization.mk (algebraMap (Base K) (CoordinateRing K) p) 1 = _
  rfl

private theorem local_eval (p : Ambient K) :
    p.eval₂ (localGround K) (localVariable K) =
      algebraMap (CoordinateRing K) (ZLocalization K) (Ideal.Quotient.mk (equationIdeal K) p) := by
  have h : MvPolynomial.aeval (variableClass K) =
      Ideal.Quotient.mkₐ (Base K) (equationIdeal K) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ i
  have he := MvPolynomial.eval₂_comp_left
    (algebraMap (CoordinateRing K) (ZLocalization K))
    (algebraMap (Base K) (CoordinateRing K)) (variableClass K) p
  change algebraMap (CoordinateRing K) (ZLocalization K)
    (p.eval₂ (algebraMap (Base K) (CoordinateRing K)) (variableClass K)) =
      p.eval₂ (localGround K) (localVariable K) at he
  rw [← he]
  change algebraMap _ _ (MvPolynomial.aeval (variableClass K) p) = _
  rw [h]
  rfl

private theorem chartValue_affine_dehomogeneous (p : Ambient K) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    chartValueHom K (affineToChartBase K
      (dehomogeneous K (Ideal.Quotient.mk (equationIdeal K) p))) =
      zInverse K ^ n * algebraMap (CoordinateRing K) (ZLocalization K)
        (Ideal.Quotient.mk (equationIdeal K) p) := by
  rw [affineToChart_dehomogeneous_mk, MvPolynomial.map_aeval]
  have hg : (chartValueHom K).comp (algebraMap (Base K) (ChartRing K)) = localGround K := by
    apply RingHom.ext
    intro p
    exact chartValue_ground K p
  have hv : (fun i => chartValueHom K (![chartCoordinate K 0, chartCoordinate K 1, 1] i)) =
      fun i => zInverse K * localVariable K i := by
    funext i
    fin_cases i
    · exact chartValue_coordinate K 0
    · exact chartValue_coordinate K 1
    · simpa using (zInverse_mul_z K).symm
  rw [hg, hv]
  change p.eval₂ (localGround K) (fun i => zInverse K * localVariable K i) = _
  rw [homogeneous_eval_scale _ _ _ _ hp, local_eval]

theorem affineToChart_chartToAffine (a : ChartRing K) :
    affineToChartBase K (chartToAffine K a) = a := by
  obtain ⟨n, a, ha, rfl⟩ :=
    Away.mk_surjective (grading K) (variableClass_degree_one K 2) a
  rw [chartToAffine_mk]
  have ha' : a ∈ grading K n := by simpa using ha
  obtain ⟨p, hp, hpa⟩ := ha'
  change Ideal.Quotient.mk (equationIdeal K) p = a at hpa
  subst a
  apply HomogeneousLocalization.val_injective
  change chartValueHom K (affineToChartBase K (dehomogeneous K
    (Ideal.Quotient.mk (equationIdeal K) p))) = _
  rw [chartValue_affine_dehomogeneous K p n hp]
  change (Localization.mk 1 ⟨variableClass K 2, _⟩ : ZLocalization K) ^ n *
    Localization.mk (Ideal.Quotient.mk (equationIdeal K) p) 1 =
      Localization.mk (Ideal.Quotient.mk (equationIdeal K) p) ⟨variableClass K 2 ^ n, _⟩
  rw [Localization.mk_pow, Localization.mk_mul]
  simp

def chartAffineEquiv : ChartRing K ≃ₐ[Base K] K[X][Y] where
  __ := chartToAffineBase K
  invFun := affineToChartBase K
  left_inv := affineToChart_chartToAffine K
  right_inv := chartToAffine_affineToChart K

@[simp] theorem chartAffineEquiv_x : chartAffineEquiv K (chartCoordinate K 0) = innerX K :=
  chartToAffine_coordinate K 0
@[simp] theorem chartAffineEquiv_y : chartAffineEquiv K (chartCoordinate K 1) = outerY K :=
  chartToAffine_coordinate K 1

def zChartAffineIso : (zChart K).toScheme ≅ Spec (CommRingCat.of K[X][Y]) :=
  zChartIso K ≪≫ Scheme.Spec.mapIso (chartAffineEquiv K).symm.toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem zChartAffineIso_base :
    (zChartAffineIso K).inv ≫ (zChart K).ι ≫ structureMorphism K =
      Spec.map (CommRingCat.ofHom (parameterMap K).toRingHom) := by
  change (Spec.map (CommRingCat.ofHom (chartAffineEquiv K).toRingHom) ≫
    (zChartIso K).inv) ≫ _ = _
  rw [Category.assoc, zChartIso_base, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact chartToAffine_ground K p

@[reassoc] theorem zChartAffineIso_ground :
    (zChartAffineIso K).inv ≫ (zChart K).ι ≫ groundMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap K K[X][Y])) := by
  rw [groundMorphism, zChartAffineIso_base_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (parameterMap K).commutes c

def complexZChartAffineIso : (zChart ℂ).toScheme ≅ Spec (CommRingCat.of ℂ[X][Y]) :=
  zChartAffineIso ℂ

section Flat
variable (L : Type*) [Field L]

theorem zChart_flat : Flat ((zChart L).ι ≫ structureMorphism L) := by
  have h : (zChart L).ι ≫ structureMorphism L =
      (zChartAffineIso L).hom ≫
        Spec.map (CommRingCat.ofHom (parameterMap L).toRingHom) := by
    apply (cancel_epi (zChartAffineIso L).inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact zChartAffineIso_base L
  rw [h]
  let : Flat (Spec.map (CommRingCat.ofHom (parameterMap L).toRingHom)) :=
    NodeSmoothing.smoothingMorphism_flat L
  infer_instance

theorem complexZChart_flat : Flat ((zChart ℂ).ι ≫ structureMorphism ℂ) := zChart_flat ℂ
end Flat

end WP.Geometry.ProjectiveSmoothing
