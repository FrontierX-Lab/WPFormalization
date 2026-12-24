import Papers.WP.Proof.Geometry.Node.ProjectiveNodeScheme
import Papers.WP.Proof.Geometry.Node.NodeCoordinateEquivalence

/-! The actual standard Z-chart is compared with the old affine XY=0 node.
All maps use genuine polynomial evaluation and homogeneous fractions. -/
noncomputable section
namespace WP.Geometry.ProjectiveNode
open Polynomial HomogeneousLocalization
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveNode

variable (K : Type*) [CommRing K]

def chartCoordinate (i : Fin 3) : ChartRing K :=
  HomogeneousLocalization.Away.mk (grading K) (variableClass_degree_one K 2)
    1 (variableClass K i) (by simpa using variableClass_degree_one K i)

theorem chartCoordinate_xy : chartCoordinate K 0 * chartCoordinate K 1 = 0 := by
  apply HomogeneousLocalization.val_injective
  simp only [chartCoordinate, HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.val_zero, Localization.mk_mul, x_mul_y, Localization.mk_zero]

def affinePolynomialMap : K[X][Y] →ₐ[K] ChartRing K where
  __ := Polynomial.eval₂RingHom (Polynomial.aeval (chartCoordinate K 0)).toRingHom
    (chartCoordinate K 1)
  commutes' c := by simp [Polynomial.algebraMap_eq]

@[simp] theorem affinePolynomialMap_inner :
    affinePolynomialMap K (NodeAlgebra.innerX K) = chartCoordinate K 0 := by
  simp [affinePolynomialMap, NodeAlgebra.innerX]

@[simp] theorem affinePolynomialMap_outer :
    affinePolynomialMap K (NodeAlgebra.outerY K) = chartCoordinate K 1 := by
  simp [affinePolynomialMap, NodeAlgebra.outerY]

def nodeToChart : NodeAlgebra.CoordinateRing K →ₐ[K] ChartRing K :=
  Ideal.Quotient.liftₐ _ (affinePolynomialMap K) (by
    change NodeAlgebra.nodeIdeal K ≤ RingHom.ker (affinePolynomialMap K).toRingHom
    rw [NodeAlgebra.nodeIdeal, Ideal.span_le]
    intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    change affinePolynomialMap K (NodeAlgebra.innerX K * NodeAlgebra.outerY K) = 0
    rw [map_mul, affinePolynomialMap_inner, affinePolynomialMap_outer]
    exact chartCoordinate_xy K)

@[simp] theorem nodeToChart_x : nodeToChart K (NodeAlgebra.xClass K) = chartCoordinate K 0 :=
  affinePolynomialMap_inner K

@[simp] theorem nodeToChart_y : nodeToChart K (NodeAlgebra.yClass K) = chartCoordinate K 1 :=
  affinePolynomialMap_outer K

variable [IsDomain K]

def dehomogeneous : CoordinateRing K →ₐ[K] NodeAlgebra.CoordinateRing K :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval ![NodeAlgebra.xClass K, NodeAlgebra.yClass K, 1]) (by
      change equationIdeal K ≤ RingHom.ker
        (MvPolynomial.aeval ![NodeAlgebra.xClass K, NodeAlgebra.yClass K, 1]).toRingHom
      rw [equationIdeal, Ideal.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      change (MvPolynomial.aeval ![NodeAlgebra.xClass K, NodeAlgebra.yClass K, 1])
        (equation K) = 0
      simpa only [equation, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one] using NodeAlgebra.xClass_mul_yClass K)

@[simp] theorem dehomogeneous_variable (i : Fin 3) :
    dehomogeneous K (variableClass K i) = ![NodeAlgebra.xClass K, NodeAlgebra.yClass K, 1] i := by
  change (MvPolynomial.aeval ![NodeAlgebra.xClass K, NodeAlgebra.yClass K, 1])
    (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ _

@[simp] theorem dehomogeneous_z :
    (dehomogeneous K).toRingHom (variableClass K 2) = 1 := dehomogeneous_variable K 2

def localDehomogeneous : Localization.Away (variableClass K 2) →+* NodeAlgebra.CoordinateRing K :=
  Localization.awayLift (dehomogeneous K).toRingHom (variableClass K 2)
    (by rw [dehomogeneous_z]; exact isUnit_one)

def chartToNode : ChartRing K →+* NodeAlgebra.CoordinateRing K :=
  (localDehomogeneous K).comp (algebraMap (ChartRing K) (Localization.Away (variableClass K 2)))

theorem chartToNode_mk (n : ℕ) (a : CoordinateRing K) (ha : a ∈ grading K (n • (1 : ℕ))) :
    chartToNode K (HomogeneousLocalization.Away.mk (grading K)
      (variableClass_degree_one K 2) n a ha) = dehomogeneous K a := by
  change Localization.awayLift (dehomogeneous K).toRingHom (variableClass K 2)
    (by rw [dehomogeneous_z]; exact isUnit_one)
    (Localization.mk a ⟨variableClass K 2 ^ n, n, rfl⟩) = (dehomogeneous K).toRingHom a
  have hv : (dehomogeneous K).toRingHom (variableClass K 2) * 1 = 1 := by simp
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (dehomogeneous K).toRingHom (variableClass K 2) a 1 hv n

@[simp] theorem chartToNode_coordinate (i : Fin 3) :
    chartToNode K (chartCoordinate K i) = ![NodeAlgebra.xClass K, NodeAlgebra.yClass K, 1] i :=
  (chartToNode_mk K 1 _ _).trans (dehomogeneous_variable K i)

theorem chartToNode_ground (c : K) :
    chartToNode K (algebraMap K (ChartRing K) c) =
      algebraMap K (NodeAlgebra.CoordinateRing K) c := by
  change chartToNode K (HomogeneousLocalization.Away.mk (grading K)
    (variableClass_degree_one K 2) 0 (algebraMap K (CoordinateRing K) c)
      (SetLike.algebraMap_mem_graded (grading K) c)) = _
  rw [chartToNode_mk]
  exact (dehomogeneous K).commutes c

def chartToNodeAlgHom : ChartRing K →ₐ[K] NodeAlgebra.CoordinateRing K where
  __ := chartToNode K
  commutes' := chartToNode_ground K

theorem chartToNode_nodeToChart (a : NodeAlgebra.CoordinateRing K) :
    chartToNode K (nodeToChart K a) = a := by
  have hh : ((chartToNodeAlgHom K).comp (nodeToChart K)).comp
      (Ideal.Quotient.mkₐ K (NodeAlgebra.nodeIdeal K)) =
        Ideal.Quotient.mkₐ K (NodeAlgebra.nodeIdeal K) := by
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro c
        change chartToNodeAlgHom K (nodeToChart K
          (algebraMap K (NodeAlgebra.CoordinateRing K) c)) = _
        rw [AlgHom.commutes, AlgHom.commutes]
        rfl
      · change chartToNode K (nodeToChart K (NodeAlgebra.xClass K)) = _
        simp
        rfl
    · change chartToNode K (nodeToChart K (NodeAlgebra.yClass K)) = _
      simp
      rfl
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (NodeAlgebra.nodeIdeal K) a
  exact AlgHom.congr_fun hh p

theorem nodeToChart_dehomogeneous_mk (p : Ambient K) :
    nodeToChart K (dehomogeneous K (Ideal.Quotient.mk (equationIdeal K) p)) =
      MvPolynomial.aeval ![chartCoordinate K 0, chartCoordinate K 1, 1] p := by
  have hh : ((nodeToChart K).comp (dehomogeneous K)).comp
      (Ideal.Quotient.mkₐ K (equationIdeal K)) =
        MvPolynomial.aeval ![chartCoordinate K 0, chartCoordinate K 1, 1] := by
    apply MvPolynomial.algHom_ext
    intro i
    change nodeToChart K (dehomogeneous K (variableClass K i)) = _
    rw [dehomogeneous_variable, MvPolynomial.aeval_X]
    fin_cases i <;> simp
  exact AlgHom.congr_fun hh p

omit [IsDomain K] in
private theorem homogeneous_eval_scale {S : Type*} [CommRing S]
    (f : K →+* S) (v : Fin 3 → S) (u : S) {p : Ambient K} {n : ℕ}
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
private def localGround : K →+* ZLocalization K :=
  (algebraMap (CoordinateRing K) (ZLocalization K)).comp (algebraMap K (CoordinateRing K))

omit [IsDomain K] in
private theorem chartValue_coordinate (i : Fin 3) :
    chartValueHom K (chartCoordinate K i) = zInverse K * localVariable K i := by
  change Localization.mk (variableClass K i) ⟨variableClass K 2 ^ 1, _⟩ =
    Localization.mk 1 ⟨variableClass K 2, _⟩ * Localization.mk (variableClass K i) 1
  rw [Localization.mk_mul]
  simp

omit [IsDomain K] in
private theorem zInverse_mul_z : zInverse K * localVariable K 2 = 1 := by
  change Localization.mk 1 ⟨variableClass K 2, _⟩ *
    algebraMap (CoordinateRing K) (ZLocalization K) (variableClass K 2) = 1
  rw [Localization.mk_eq_mk']
  exact (mul_comm _ _).trans
    (IsLocalization.Away.mul_invSelf (S := ZLocalization K) (variableClass K 2))

omit [IsDomain K] in
private theorem chartValue_ground (c : K) :
    chartValueHom K (algebraMap K (ChartRing K) c) = localGround K c := by
  change Localization.mk (algebraMap K (CoordinateRing K) c) 1 = _
  rfl

omit [IsDomain K] in
private theorem local_eval (p : Ambient K) :
    p.eval₂ (localGround K) (localVariable K) =
      algebraMap (CoordinateRing K) (ZLocalization K) (Ideal.Quotient.mk (equationIdeal K) p) := by
  have hh : MvPolynomial.aeval (variableClass K) = Ideal.Quotient.mkₐ K (equationIdeal K) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ i
  have he := MvPolynomial.eval₂_comp_left
    (algebraMap (CoordinateRing K) (ZLocalization K)) (algebraMap K (CoordinateRing K))
    (variableClass K) p
  change algebraMap (CoordinateRing K) (ZLocalization K)
    (p.eval₂ (algebraMap K (CoordinateRing K)) (variableClass K)) =
      p.eval₂ (localGround K) (localVariable K) at he
  rw [← he]
  change algebraMap _ _ (MvPolynomial.aeval (variableClass K) p) = _
  rw [hh]
  rfl

private theorem chartValue_node_dehomogeneous (p : Ambient K) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    chartValueHom K (nodeToChart K (dehomogeneous K (Ideal.Quotient.mk (equationIdeal K) p))) =
      zInverse K ^ n * algebraMap (CoordinateRing K) (ZLocalization K)
        (Ideal.Quotient.mk (equationIdeal K) p) := by
  rw [nodeToChart_dehomogeneous_mk, MvPolynomial.map_aeval]
  have hg : (chartValueHom K).comp (algebraMap K (ChartRing K)) = localGround K := by
    ext c
    exact chartValue_ground K c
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


theorem nodeToChart_chartToNode (a : ChartRing K) :
    nodeToChart K (chartToNode K a) = a := by
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (grading K) (variableClass_degree_one K 2) a
  rw [chartToNode_mk]
  have ha' : a ∈ grading K n := by simpa using ha
  obtain ⟨p, hp, hpa⟩ := ha'
  change Ideal.Quotient.mk (equationIdeal K) p = a at hpa
  subst a
  apply HomogeneousLocalization.val_injective
  change chartValueHom K (nodeToChart K (dehomogeneous K
      (Ideal.Quotient.mk (equationIdeal K) p))) = _
  rw [chartValue_node_dehomogeneous K p n hp]
  change (Localization.mk 1 ⟨variableClass K 2, _⟩ : ZLocalization K) ^ n *
    Localization.mk (Ideal.Quotient.mk (equationIdeal K) p) 1 =
      Localization.mk (Ideal.Quotient.mk (equationIdeal K) p) ⟨variableClass K 2 ^ n, _⟩
  rw [Localization.mk_pow, Localization.mk_mul]
  simp

def chartNodeEquiv : ChartRing K ≃ₐ[K] NodeAlgebra.CoordinateRing K where
  __ := chartToNodeAlgHom K
  invFun := nodeToChart K
  left_inv := nodeToChart_chartToNode K
  right_inv := chartToNode_nodeToChart K

@[simp] theorem chartNodeEquiv_x : chartNodeEquiv K (chartCoordinate K 0) = NodeAlgebra.xClass K :=
  chartToNode_coordinate K 0

@[simp] theorem chartNodeEquiv_y : chartNodeEquiv K (chartCoordinate K 1) = NodeAlgebra.yClass K :=
  chartToNode_coordinate K 1


open AlgebraicGeometry CategoryTheory

def zChartNodeIso : (zChart K).toScheme ≅ Spec (CommRingCat.of (NodeAlgebra.CoordinateRing K)) :=
  zChartIso K ≪≫ Scheme.Spec.mapIso (chartNodeEquiv K).symm.toRingEquiv.toCommRingCatIso.op

theorem zChartNodeIso_base :
    (zChartNodeIso K).inv ≫ (zChart K).ι ≫ structureMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap K (NodeAlgebra.CoordinateRing K))) := by
  change (Spec.map (CommRingCat.ofHom (chartNodeEquiv K).toRingHom) ≫
    (zChartIso K).inv) ≫ _ = _
  rw [Category.assoc, zChartIso_base, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact chartToNode_ground K c


def nodeChartEmbedding : Spec (CommRingCat.of (NodeAlgebra.CoordinateRing K)) ⟶ conic K :=
  (zChartNodeIso K).inv ≫ (zChart K).ι

theorem nodeChartEmbedding_isOpenImmersion : IsOpenImmersion (nodeChartEmbedding K) := by
  dsimp only [nodeChartEmbedding]
  infer_instance

theorem nodeChartEmbedding_base : nodeChartEmbedding K ≫ structureMorphism K =
    Spec.map (CommRingCat.ofHom (algebraMap K (NodeAlgebra.CoordinateRing K))) := by
  simpa only [nodeChartEmbedding, Category.assoc] using zChartNodeIso_base K

def complexZChartNodeIso : (zChart ℂ).toScheme ≅
    Spec (CommRingCat.of (NodeAlgebra.CoordinateRing ℂ)) := zChartNodeIso ℂ

end WP.Geometry.ProjectiveNode
