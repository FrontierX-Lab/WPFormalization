import Papers.WP.Proof.Geometry.Node.OriginalConicExtResidueTransitions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry WP.Geometry.ConicNativeExt
namespace WP.Geometry.NodeBalancedDifferentials
variable (K : Type) [Field K]

abbrev NodeRing := NodeAlgebra.CoordinateRing K
abbrev LaurentForms := Ω[LaurentPolynomial K⁄K]

/-- A genuine logarithmic differential with polynomial coefficient on one normalization branch. -/
def polynomialLog (p : K[X]) : LaurentForms K :=
  Polynomial.toLaurent p • logarithmicDifferential K

@[simp] theorem polynomialLog_zero : polynomialLog K 0 = 0 := by
  simp only [polynomialLog, map_zero, zero_smul]

@[simp] theorem polynomialLog_add (p q : K[X]) :
    polynomialLog K (p + q) = polynomialLog K p + polynomialLog K q := by
  simp only [polynomialLog, map_add, add_smul]

@[simp] theorem polynomialLog_neg (p : K[X]) :
    polynomialLog K (-p) = -polynomialLog K p := by
  simp only [polynomialLog, map_neg, neg_smul]

@[simp] theorem polynomialLog_mul (p q : K[X]) :
    polynomialLog K (p * q) = Polynomial.toLaurent p • polynomialLog K q := by
  simp only [polynomialLog, map_mul, mul_smul]

/-- Residue is the old actual Laurent differential functional, not a new coefficient convention. -/
@[simp] theorem residue_polynomialLog (p : K[X]) :
    laurentResidue K (polynomialLog K p) = p.coeff 0 :=
  laurentResidue_polynomial_log K p

theorem polynomialLog_coordinate (p : K[X]) :
    laurentDifferentialCoordinate K (polynomialLog K p) =
      Polynomial.toLaurent p * LaurentPolynomial.T (-1) := by
  simp only [polynomialLog, logarithmicDifferential, map_smul,
    laurentDifferentialCoordinate_D_X, smul_eq_mul, mul_one]

/-- The genuine differential coordinate identifies polynomial-log coefficients injectively. -/
theorem polynomialLog_injective : Function.Injective (polynomialLog K) := by
  intro p q hpq
  have h := congrArg (laurentDifferentialCoordinate K) hpq
  rw [polynomialLog_coordinate, polynomialLog_coordinate] at h
  exact Polynomial.toLaurent_injective ((LaurentPolynomial.isUnit_T (-1)).mul_left_inj.mp h)

/-- Actual two-branch differential values. The two coordinates are true Laurent Kähler modules. -/
def BranchPair := LaurentForms K × LaurentForms K

instance : AddCommGroup (BranchPair K) :=
  inferInstanceAs (AddCommGroup (LaurentForms K × LaurentForms K))

/-- The original node acts by its actual two polynomial branch restrictions. -/
instance branchPairModule : Module (NodeRing K) (BranchPair K) where
  smul a ω := (Polynomial.toLaurent (NodeAlgebra.leftBranch K a) • ω.1,
    Polynomial.toLaurent (NodeAlgebra.rightBranch K a) • ω.2)
  one_smul ω := by
    apply Prod.ext
    · change Polynomial.toLaurent (NodeAlgebra.leftBranch K 1) • ω.1 = ω.1
      rw [map_one, map_one, one_smul]
    · change Polynomial.toLaurent (NodeAlgebra.rightBranch K 1) • ω.2 = ω.2
      rw [map_one, map_one, one_smul]
  mul_smul a b ω := by
    apply Prod.ext
    · change Polynomial.toLaurent (NodeAlgebra.leftBranch K (a * b)) • ω.1 =
        Polynomial.toLaurent (NodeAlgebra.leftBranch K a) •
          (Polynomial.toLaurent (NodeAlgebra.leftBranch K b) • ω.1)
      rw [map_mul, map_mul, mul_smul]
    · change Polynomial.toLaurent (NodeAlgebra.rightBranch K (a * b)) • ω.2 =
        Polynomial.toLaurent (NodeAlgebra.rightBranch K a) •
          (Polynomial.toLaurent (NodeAlgebra.rightBranch K b) • ω.2)
      rw [map_mul, map_mul, mul_smul]
  smul_zero a := by apply Prod.ext <;> exact smul_zero _
  smul_add a ω η := by apply Prod.ext <;> exact smul_add _ _ _
  add_smul a b ω := by
    apply Prod.ext
    · change Polynomial.toLaurent (NodeAlgebra.leftBranch K (a + b)) • ω.1 =
        Polynomial.toLaurent (NodeAlgebra.leftBranch K a) • ω.1 +
          Polynomial.toLaurent (NodeAlgebra.leftBranch K b) • ω.1
      rw [map_add, map_add, add_smul]
    · change Polynomial.toLaurent (NodeAlgebra.rightBranch K (a + b)) • ω.2 =
        Polynomial.toLaurent (NodeAlgebra.rightBranch K a) • ω.2 +
          Polynomial.toLaurent (NodeAlgebra.rightBranch K b) • ω.2
      rw [map_add, map_add, add_smul]
  zero_smul ω := by
    apply Prod.ext
    · change Polynomial.toLaurent (NodeAlgebra.leftBranch K 0) • ω.1 = 0
      rw [map_zero, map_zero, zero_smul]
    · change Polynomial.toLaurent (NodeAlgebra.rightBranch K 0) • ω.2 = 0
      rw [map_zero, map_zero, zero_smul]

@[simp] theorem branch_smul_fst (a : NodeRing K) (ω : BranchPair K) :
    (a • ω).1 = Polynomial.toLaurent (NodeAlgebra.leftBranch K a) • ω.1 := rfl

@[simp] theorem branch_smul_snd (a : NodeRing K) (ω : BranchPair K) :
    (a • ω).2 = Polynomial.toLaurent (NodeAlgebra.rightBranch K a) • ω.2 := rfl

/-- The actual sum of the two differential residues. -/
def residueSum (ω : BranchPair K) : K := laurentResidue K ω.1 + laurentResidue K ω.2

/-- At most a simple pole at the origin of the actual affine normalization branch. -/
def SimplePole (ω : LaurentForms K) : Prop := ∃ p : K[X], ω = polynomialLog K p

/-- Multiplication by the actual branch coordinate clears exactly the logarithmic pole. -/
theorem polynomialLog_regularized (p : K[X]) :
    LaurentPolynomial.T 1 * laurentDifferentialCoordinate K (polynomialLog K p) =
      Polynomial.toLaurent p := by
  rw [polynomialLog_coordinate]
  have ht : (LaurentPolynomial.T 1 : LaurentPolynomial K) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  calc
    _ = Polynomial.toLaurent p * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
    _ = _ := by rw [ht, mul_one]

/-- SimplePole is independently equivalent to regularity after one actual coordinate factor. -/
theorem simplePole_iff_regularizedCoefficient (ω : LaurentForms K) :
    SimplePole K ω ↔ ∃ p : K[X],
      LaurentPolynomial.T 1 * laurentDifferentialCoordinate K ω = Polynomial.toLaurent p := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, polynomialLog_regularized K p⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, (laurentDifferentialCoordinate K).injective ?_⟩
    apply (LaurentPolynomial.isUnit_T 1).mul_right_injective
    exact hp.trans (polynomialLog_regularized K p).symm

/-- Independent Rosenlicht condition on actual differentials; no Ext or W occurs here. -/
def Balanced (ω : BranchPair K) : Prop :=
  SimplePole K ω.1 ∧ SimplePole K ω.2 ∧ residueSum K ω = 0

theorem branch_origins_eq (a : NodeRing K) :
    (NodeAlgebra.leftBranch K a).coeff 0 = (NodeAlgebra.rightBranch K a).coeff 0 :=
  NodeAlgebra.nodeResidue_eq_right K a

/-- The real residue-balanced simple-pole differentials are closed under the actual node action. -/
def balancedSubmodule : Submodule (NodeRing K) (BranchPair K) where
  carrier := {ω | Balanced K ω}
  zero_mem' := by
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ?_⟩
    · exact (polynomialLog_zero K).symm
    · exact (polynomialLog_zero K).symm
    · change laurentResidue K (0 : LaurentForms K) + laurentResidue K (0 : LaurentForms K) = 0
      simp only [map_zero, add_zero]
  add_mem' := by
    intro ω η hω hη
    rcases hω with ⟨⟨p, hp⟩, ⟨q, hq⟩, hr⟩
    rcases hη with ⟨⟨r, hr'⟩, ⟨s, hs⟩, ht⟩
    refine ⟨⟨p + r, ?_⟩, ⟨q + s, ?_⟩, ?_⟩
    · change ω.1 + η.1 = _
      rw [hp, hr', polynomialLog_add]
    · change ω.2 + η.2 = _
      rw [hq, hs, polynomialLog_add]
    · change laurentResidue K (ω.1 + η.1) + laurentResidue K (ω.2 + η.2) = 0
      rw [map_add, map_add]
      change laurentResidue K ω.1 + laurentResidue K ω.2 = 0 at hr
      change laurentResidue K η.1 + laurentResidue K η.2 = 0 at ht
      calc
        _ = (laurentResidue K ω.1 + laurentResidue K ω.2) +
            (laurentResidue K η.1 + laurentResidue K η.2) := by abel
        _ = 0 := by rw [hr, ht, add_zero]
  smul_mem' := by
    intro a ω hω
    rcases hω with ⟨⟨p, hp⟩, ⟨q, hq⟩, hr⟩
    refine ⟨⟨NodeAlgebra.leftBranch K a * p, ?_⟩,
      ⟨NodeAlgebra.rightBranch K a * q, ?_⟩, ?_⟩
    · rw [branch_smul_fst, hp, polynomialLog_mul]
    · rw [branch_smul_snd, hq, polynomialLog_mul]
    · have hpq : p.coeff 0 + q.coeff 0 = 0 := by
        simpa only [residueSum, hp, hq, residue_polynomialLog] using hr
      change laurentResidue K ((a • ω).1) + laurentResidue K ((a • ω).2) = 0
      rw [branch_smul_fst, branch_smul_snd, hp, hq,
        ← polynomialLog_mul, ← polynomialLog_mul, residue_polynomialLog,
        residue_polynomialLog, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
        ← branch_origins_eq K a, ← mul_add, hpq, mul_zero]

abbrev BalancedForms := balancedSubmodule K

/-- The old two actual branch differentials of a node function, with forced opposite signs. -/
def nodeForm (a : NodeRing K) : BranchPair K :=
  (polynomialLog K (NodeAlgebra.leftBranch K a), -polynomialLog K (NodeAlgebra.rightBranch K a))

/-- Actual node functions give balanced forms, by the true common-origin equation. -/
theorem nodeForm_balanced (a : NodeRing K) : Balanced K (nodeForm K a) := by
  refine ⟨⟨NodeAlgebra.leftBranch K a, rfl⟩, ⟨-NodeAlgebra.rightBranch K a, ?_⟩, ?_⟩
  · exact (polynomialLog_neg K _).symm
  · change laurentResidue K (polynomialLog K (NodeAlgebra.leftBranch K a)) +
      laurentResidue K (-polynomialLog K (NodeAlgebra.rightBranch K a)) = 0
    rw [map_neg, residue_polynomialLog, residue_polynomialLog, branch_origins_eq]
    exact add_neg_cancel _

/-- Actual node functions act on the independent differential model by an A-linear map. -/
def nodeFormMap : NodeRing K →ₗ[NodeRing K] BalancedForms K where
  toFun a := ⟨nodeForm K a, nodeForm_balanced K a⟩
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · change polynomialLog K (NodeAlgebra.leftBranch K (a + b)) =
        polynomialLog K (NodeAlgebra.leftBranch K a) + polynomialLog K (NodeAlgebra.leftBranch K b)
      rw [map_add, polynomialLog_add]
    · change -polynomialLog K (NodeAlgebra.rightBranch K (a + b)) =
        -polynomialLog K (NodeAlgebra.rightBranch K a) +
          -polynomialLog K (NodeAlgebra.rightBranch K b)
      rw [map_add, polynomialLog_add, neg_add]
  map_smul' a b := by
    apply Subtype.ext
    apply Prod.ext
    · change polynomialLog K (NodeAlgebra.leftBranch K (a * b)) = _
      rw [map_mul, polynomialLog_mul]
      rfl
    · change -polynomialLog K (NodeAlgebra.rightBranch K (a * b)) = _
      rw [map_mul, polynomialLog_mul]
      exact (smul_neg _ _).symm

@[simp] theorem coordinate_left_inverse (p : NodeAlgebra.branchAlgebra K) :
    NodeAlgebra.leftBranch K ((NodeAlgebra.coordinateEquiv K).symm p) = p.val.1 :=
  congrArg (fun a : NodeAlgebra.branchAlgebra K => a.val.1)
    ((NodeAlgebra.coordinateEquiv K).apply_symm_apply p)

@[simp] theorem coordinate_right_inverse (p : NodeAlgebra.branchAlgebra K) :
    NodeAlgebra.rightBranch K ((NodeAlgebra.coordinateEquiv K).symm p) = p.val.2 :=
  congrArg (fun a : NodeAlgebra.branchAlgebra K => a.val.2)
    ((NodeAlgebra.coordinateEquiv K).apply_symm_apply p)

theorem nodeFormMap_injective : Function.Injective (nodeFormMap K) := by
  intro a b hab
  have hl : NodeAlgebra.leftBranch K a = NodeAlgebra.leftBranch K b :=
    polynomialLog_injective K (congrArg (fun ω : BalancedForms K => ω.val.1) hab)
  have hr : NodeAlgebra.rightBranch K a = NodeAlgebra.rightBranch K b :=
    polynomialLog_injective K (neg_injective
      (congrArg (fun ω : BalancedForms K => ω.val.2) hab))
  apply (NodeAlgebra.coordinateEquiv K).injective
  apply Subtype.ext
  exact Prod.ext hl hr

/-- Every independently balanced simple-pole pair, not just an Ext image, has a node coefficient. -/
theorem nodeFormMap_surjective : Function.Surjective (nodeFormMap K) := by
  intro ω
  rcases ω.property with ⟨⟨p, hp⟩, ⟨q, hq⟩, hr⟩
  have hpq : p.coeff 0 + q.coeff 0 = 0 := by
    simpa only [residueSum, hp, hq, residue_polynomialLog] using hr
  let pair : NodeAlgebra.branchAlgebra K := ⟨(p, -q), by
    change p.coeff 0 = (-q).coeff 0
    rw [Polynomial.coeff_neg]
    exact eq_neg_of_add_eq_zero_left hpq⟩
  refine ⟨(NodeAlgebra.coordinateEquiv K).symm pair, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change polynomialLog K (NodeAlgebra.leftBranch K
      ((NodeAlgebra.coordinateEquiv K).symm pair)) = ω.val.1
    rw [coordinate_left_inverse]
    exact hp.symm
  · change -polynomialLog K (NodeAlgebra.rightBranch K
      ((NodeAlgebra.coordinateEquiv K).symm pair)) = ω.val.2
    rw [coordinate_right_inverse]
    change -polynomialLog K (-q) = ω.val.2
    rw [polynomialLog_neg, neg_neg]
    exact hq.symm

/-- The ACTUAL node algebra is the independently defined residue-balanced differential module. -/
def nodeFrame : NodeRing K ≃ₗ[NodeRing K] BalancedForms K :=
  LinearEquiv.ofBijective (nodeFormMap K) ⟨nodeFormMap_injective K, nodeFormMap_surjective K⟩

@[simp] theorem nodeFrame_apply (a : NodeRing K) : (nodeFrame K a).val = nodeForm K a := rfl

/-- The normalization is fixed by genuine dx/x and -dy/y, including characteristic two. -/
theorem nodeFrame_one : (nodeFrame K 1).val =
    (logarithmicDifferential K, -logarithmicDifferential K) := by
  change (polynomialLog K (NodeAlgebra.leftBranch K 1),
    -polynomialLog K (NodeAlgebra.rightBranch K 1)) = _
  simp only [map_one, polynomialLog, one_smul]

/-- Both true branch residues evaluate at the SAME original common-origin coefficient. -/
theorem nodeFrame_residues (a : NodeRing K) :
    laurentResidue K (nodeFrame K a).val.1 = NodeAlgebra.nodeResidue K a ∧
      laurentResidue K (nodeFrame K a).val.2 = -NodeAlgebra.nodeResidue K a := by
  constructor
  · change laurentResidue K (polynomialLog K (NodeAlgebra.leftBranch K a)) =
      (NodeAlgebra.leftBranch K a).coeff 0
    exact residue_polynomialLog K _
  · change laurentResidue K (-polynomialLog K (NodeAlgebra.rightBranch K a)) = _
    rw [map_neg, residue_polynomialLog]
    exact congrArg (fun x : K => -x) (NodeAlgebra.nodeResidue_eq_right K a).symm

/-- The model's genuine differential residues balance; no cohomological trace is assigned. -/
theorem residue_balance (ω : BalancedForms K) :
    laurentResidue K ω.val.1 + laurentResidue K ω.val.2 = 0 := ω.property.2.2

end WP.Geometry.NodeBalancedDifferentials
