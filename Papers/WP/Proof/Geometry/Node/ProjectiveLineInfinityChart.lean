import Papers.WP.Proof.Geometry.Node.ProjectiveLineChartCover

/-! The actual U0-nonvanishing Proj chart, with coordinate U1/U0.
It is the polynomial affine line, and its embedding is the old coordinate-swap chart. -/
noncomputable section
namespace WP.Geometry.ProjectiveLineInfinity
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open ProjectiveNodeComponents ProjectiveBranchCover
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [CommRing K]

abbrev Chart := HomogeneousLocalization.Away (lineGrading K) (MvPolynomial.X 0)
theorem degree : MvPolynomial.X (0 : Fin 2) ∈ lineGrading K 1 :=
  MvPolynomial.isHomogeneous_X K 0

def coordinate : Chart K := Away.mk (lineGrading K) (degree K) 1 (MvPolynomial.X 1)
  (by simpa using lineZDegree K)

def toPrimary : Chart K →+* LineChart K :=
  HomogeneousLocalization.map (flipGraded K) (by
    rintro a ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp [flipGraded, flipPolynomial])

def fromPrimary : LineChart K →+* Chart K :=
  HomogeneousLocalization.map (flipGraded K) (by
    rintro a ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp [flipGraded, flipPolynomial])

theorem to_from (a : LineChart K) : toPrimary K (fromPrimary K a) = a := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective a
  apply HomogeneousLocalization.val_injective
  change Localization.mk (flipGraded K (flipGraded K c.num))
    ⟨flipGraded K (flipGraded K c.den), _⟩ = _
  simp only [flipGraded_twice]
  rfl

theorem from_to (a : Chart K) : fromPrimary K (toPrimary K a) = a := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective a
  apply HomogeneousLocalization.val_injective
  change Localization.mk (flipGraded K (flipGraded K c.num))
    ⟨flipGraded K (flipGraded K c.den), _⟩ = _
  simp only [flipGraded_twice]
  rfl

def primaryEquiv : Chart K ≃+* LineChart K where
  __ := toPrimary K
  invFun := fromPrimary K
  left_inv := from_to K
  right_inv := to_from K

@[simp] theorem toPrimary_coordinate : toPrimary K (coordinate K) = lineCoordinate K := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (flipGraded K (MvPolynomial.X 1))
    ⟨flipGraded K (MvPolynomial.X 0 ^ 1), _⟩ = _
  simp [flipGraded, flipPolynomial, lineCoordinate, Away.val_mk]

theorem toPrimary_mk (n : ℕ) (p : LineAmbient K)
    (hp : p ∈ lineGrading K (n • (1 : ℕ))) :
    toPrimary K (Away.mk (lineGrading K) (degree K) n p hp) =
      Away.mk (lineGrading K) (lineZDegree K) n (flipGraded K p)
        ((flipGraded K).map_mem hp) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (flipGraded K p) ⟨flipGraded K (MvPolynomial.X 0 ^ n), _⟩ = _
  simp [flipGraded, flipPolynomial, Away.val_mk]

variable [IsDomain K]
def polynomialEquiv : Chart K ≃+* Polynomial K :=
  (primaryEquiv K).trans (lineChartEquiv K).toRingEquiv

@[simp] theorem polynomialEquiv_coordinate : polynomialEquiv K (coordinate K) = Polynomial.X := by
  change lineChartEquiv K (toPrimary K (coordinate K)) = _
  rw [toPrimary_coordinate]
  exact lineChartEvaluation_coordinate K

theorem polynomialEquiv_ground (c : K) : polynomialEquiv K
    (Away.mk (lineGrading K) (degree K) 0 (MvPolynomial.C c)
      (by
        change (MvPolynomial.C c).IsHomogeneous 0
        exact MvPolynomial.isHomogeneous_C (Fin 2) c)) = Polynomial.C c := by
  rw [polynomialEquiv, RingEquiv.trans_apply]
  change lineChartEvaluation K (toPrimary K (Away.mk (lineGrading K) (degree K) 0
    (MvPolynomial.C c) _)) = _
  rw [toPrimary_mk, lineChartEvaluation_mk]
  simp [flipGraded, flipPolynomial, lineEvaluation]

def chartIso : (Proj.basicOpen (lineGrading K) (MvPolynomial.X 0)).toScheme ≅
    Spec (CommRingCat.of (Polynomial K)) :=
  Proj.basicOpenIsoSpec (lineGrading K) (MvPolynomial.X 0) (degree K) Nat.zero_lt_one ≪≫
    Scheme.Spec.mapIso (polynomialEquiv K).symm.toCommRingCatIso.op

def embedding : Spec (CommRingCat.of (Polynomial K)) ⟶ projectiveLine K :=
  (chartIso K).inv ≫ (Proj.basicOpen (lineGrading K) (MvPolynomial.X 0)).ι

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem embedding_eq_alternate : embedding K = alternateChartEmbedding K := by
  have h := Proj.awayι_comp_map (flipGraded K) (flip_relevant K) Nat.zero_lt_one
    (MvPolynomial.X (0 : Fin 2)) (degree K)
  have hs : flipGraded K (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 1 := by
    simp [flipGraded, flipPolynomial]
  have natural' (t : LineAmbient K) (ht : flipGraded K (MvPolynomial.X 0) = t) :
      Proj.awayι (lineGrading K) t (ht ▸ (flipGraded K).map_mem (degree K))
        Nat.zero_lt_one ≫ flipMorphism K =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (flipGraded K)
        (P := Submonoid.powers (MvPolynomial.X (0 : Fin 2)))
        (Q := Submonoid.powers t) (by
          rintro a ⟨n, rfl⟩
          refine ⟨n, ?_⟩
          rw [map_pow, ht]))) ≫
        Proj.awayι (lineGrading K) (MvPolynomial.X 0) (degree K) Nat.zero_lt_one := by
    subst t
    exact h
  have natural := natural' _ hs
  change Spec.map (CommRingCat.ofHom (polynomialEquiv K).toRingHom) ≫
    Proj.awayι (lineGrading K) (MvPolynomial.X 0) (degree K) Nat.zero_lt_one =
    (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
      Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one) ≫
        flipMorphism K
  rw [Category.assoc, natural, ← Category.assoc, ← Spec.map_comp]
  rfl

end WP.Geometry.ProjectiveLineInfinity
