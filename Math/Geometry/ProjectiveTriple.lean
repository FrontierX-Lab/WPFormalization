import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! Ordered triples of distinct points on the actual projective line.

The underlying projective line is `OnePoint K`, with Mathlib's explicit equivalence
to `ℙ K (Fin 2 → K)` and its Möbius action. This module constructs its configuration
orbit quotient. It does not identify that quotient with a Deligne--Mumford stack,
and supplies no cohomology, intersection-number, or WP-measure instance.
-/
noncomputable section
namespace WP.Geometry.ProjectiveTriple
open Matrix OnePoint

variable {K : Type*} [Field K] [DecidableEq K]

/-- Möbius transformations fixing the standard three points are scalar matrices. -/
theorem fixing_standard_triple_mem_center (g : GL (Fin 2) K)
    (hinfty : g • (∞ : OnePoint K) = ∞)
    (hzero : g • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (hone : g • ((1 : K) : OnePoint K) = ((1 : K) : OnePoint K)) :
    g ∈ Subgroup.center (GL (Fin 2) K) := by
  have hc : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hinfty
  have hb : g 0 1 = 0 := by
    simpa [GeneralLinearGroup.fixpointPolynomial] using
      GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff.mpr hzero
  have hd : g 1 1 = g 0 0 := by
    simpa [GeneralLinearGroup.fixpointPolynomial, hc, hb, sub_eq_zero] using
      GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff.mpr hone
  apply GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  refine ⟨g 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar, Matrix.diagonal, hc, hb, hd]

/-- The same stabilizer statement in the effective projective group. -/
theorem fixing_standard_triple_pgl_eq_one (g : GL (Fin 2) K)
    (hinfty : g • (∞ : OnePoint K) = ∞)
    (hzero : g • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (hone : g • ((1 : K) : OnePoint K) = ((1 : K) : OnePoint K)) :
    ProjGenLinGroup.mk g = 1 :=
  ProjGenLinGroup.mk_eq_one.mpr (fixing_standard_triple_mem_center g hinfty hzero hone)

/-- The projective action transported along Mathlib's projectivization equivalence. -/
instance instMulActionProjGenLinGroupFinOfNatNatOnePoint_wPFormalization : MulAction (ProjGenLinGroup (Fin 2) K) (OnePoint K) :=
  (OnePoint.equivProjectivization K).mulAction (ProjGenLinGroup (Fin 2) K)

@[simp] theorem pgl_mk_smul (g : GL (Fin 2) K) (x : OnePoint K) :
    ProjGenLinGroup.mk g • x = g • x := rfl

/-- Ordered distinct triples, before taking any quotient. -/
abbrev Configuration (K : Type*) := Fin 3 ↪ OnePoint K

/-- The ordered triple `(∞, 0, 1)`. -/
def standard (K : Type*) [Field K] : Configuration K where
  toFun := ![∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K)]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

omit [DecidableEq K] in
@[simp] theorem standard_zero : standard K 0 = ∞ := rfl
omit [DecidableEq K] in
@[simp] theorem standard_one : standard K 1 = ((0 : K) : OnePoint K) := rfl
omit [DecidableEq K] in
@[simp] theorem standard_two : standard K 2 = ((1 : K) : OnePoint K) := rfl

/-- Sending one specified projective point to infinity needs no abstract existence axiom. -/
theorem exists_smul_eq_infty (x : OnePoint K) :
    ∃ g : GL (Fin 2) K, g • x = ∞ := by
  cases x with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe a =>
    let g : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -a]
      (by simp [Matrix.det_fin_two])
    refine ⟨g, ?_⟩
    simp [OnePoint.smul_some_eq_ite, g]

/-- An affine Möbius map sends two distinct finite points to zero and one. -/
theorem exists_fix_infty_smul_pair (b c : K) (hbc : b ≠ c) :
    ∃ g : GL (Fin 2) K,
      g • (∞ : OnePoint K) = ∞ ∧
      g • (b : OnePoint K) = ((0 : K) : OnePoint K) ∧
      g • (c : OnePoint K) = ((1 : K) : OnePoint K) := by
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  let g : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![1, -b; 0, c - b]
    (by simpa [Matrix.det_fin_two] using hcb)
  refine ⟨g, ?_, ?_, ?_⟩
  · simp [OnePoint.smul_infty_eq_ite, g]
  · simp [OnePoint.smul_some_eq_ite, g, hcb]
  · simp [OnePoint.smul_some_eq_ite, g, hcb, ← sub_eq_add_neg]

/-- Every actual ordered triple of distinct projective points has a normalization. -/
theorem exists_normalizing_gl (p : Configuration K) :
    ∃ g : GL (Fin 2) K, g • p = standard K := by
  obtain ⟨g, hg⟩ := exists_smul_eq_infty (p 0)
  have h1 : g • p 1 ≠ (∞ : OnePoint K) := by
    rw [← hg]
    exact fun h => (by decide : (1 : Fin 3) ≠ 0) (p.injective ((MulAction.injective g) h))
  have h2 : g • p 2 ≠ (∞ : OnePoint K) := by
    rw [← hg]
    exact fun h => (by decide : (2 : Fin 3) ≠ 0) (p.injective ((MulAction.injective g) h))
  obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp h1
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp h2
  have hbc : b ≠ c := by
    intro heq
    have h : g • p 1 = g • p 2 :=
      hb.symm.trans ((congrArg (fun x : K => (x : OnePoint K)) heq).trans hc)
    exact (by decide : (1 : Fin 3) ≠ 2) (p.injective ((MulAction.injective g) h))
  obtain ⟨a, ha0, ha1, ha2⟩ := exists_fix_infty_smul_pair b c hbc
  refine ⟨a * g, ?_⟩
  ext i
  fin_cases i <;> simp only [Function.Embedding.smul_apply, mul_smul]
  · simpa [hg] using ha0
  · simpa [← hb] using ha1
  · simpa [← hc] using ha2

@[simp] theorem pgl_mk_smul_configuration (g : GL (Fin 2) K) (p : Configuration K) :
    ProjGenLinGroup.mk g • p = g • p := by
  ext i
  exact pgl_mk_smul g (p i)

/-- The ordered standard triple has no nontrivial projective automorphism. -/
theorem standard_stabilizer_eq_one (g : ProjGenLinGroup (Fin 2) K)
    (hg : g • standard K = standard K) : g = 1 := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  apply fixing_standard_triple_pgl_eq_one g
  · simpa using congrArg (fun p : Configuration K => p 0) hg
  · simpa using congrArg (fun p : Configuration K => p 1) hg
  · simpa using congrArg (fun p : Configuration K => p 2) hg

/-- Normalization is unique in PGL₂, without requiring a choice of scalar representative. -/
theorem normalizing_pgl_unique (p : Configuration K)
    {g h : ProjGenLinGroup (Fin 2) K}
    (hg : g • p = standard K) (hh : h • p = standard K) : g = h := by
  have hfix : (g * h⁻¹) • standard K = standard K := by
    calc
      (g * h⁻¹) • standard K = g • p := by rw [← hh, mul_smul, inv_smul_smul]
      _ = standard K := hg
  have heq := standard_stabilizer_eq_one (g * h⁻¹) hfix
  exact mul_inv_eq_one.mp heq

theorem existsUnique_normalizing_pgl (p : Configuration K) :
    ∃! g : ProjGenLinGroup (Fin 2) K, g • p = standard K := by
  obtain ⟨g, hg⟩ := exists_normalizing_gl p
  have hg' : ProjGenLinGroup.mk g • p = standard K := by simpa using hg
  exact ⟨ProjGenLinGroup.mk g, hg', fun h hh => normalizing_pgl_unique p hh hg'⟩

/-- Every labeled distinct triple has trivial projective stabilizer. -/
theorem smul_eq_self_iff (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K) :
    g • p = p ↔ g = 1 := by
  refine ⟨fun hg => ?_, fun hg => by simp [hg]⟩
  obtain ⟨a, ha, _⟩ := existsUnique_normalizing_pgl p
  have hag : (a * g) • p = standard K := by rw [mul_smul, hg, ha]
  have heq : a * g = a * 1 := by
    simpa using normalizing_pgl_unique p hag ha
  exact mul_left_cancel heq

/-- Actual projective configurations form one orbit. -/
instance : MulAction.IsPretransitive (ProjGenLinGroup (Fin 2) K) (Configuration K) where
  exists_smul_eq p q := by
    obtain ⟨g, hg, _⟩ := existsUnique_normalizing_pgl p
    obtain ⟨h, hh, _⟩ := existsUnique_normalizing_pgl q
    refine ⟨h⁻¹ * g, ?_⟩
    rw [mul_smul, hg, ← hh, inv_smul_smul]

/-- The orbit quotient of the concrete configuration space, not a predefined singleton. -/
def OrbitQuotient (K : Type*) [Field K] [DecidableEq K] :=
  MulAction.orbitRel.Quotient (ProjGenLinGroup (Fin 2) K) (Configuration K)

def projection (p : Configuration K) : OrbitQuotient K :=
  Quotient.mk (MulAction.orbitRel (ProjGenLinGroup (Fin 2) K) (Configuration K)) p

theorem projection_surjective : Function.Surjective (projection (K := K)) :=
  Quotient.mk_surjective

/-- The quotient relation is exactly the actual projective group orbit relation. -/
theorem projection_eq_iff (p q : Configuration K) :
    projection p = projection q ↔ ∃ g : ProjGenLinGroup (Fin 2) K, g • p = q := by
  change Quotient.mk _ p = Quotient.mk _ q ↔ _
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

/-- Every actual configuration projects to the class of the standard triple. -/
theorem projection_eq_standard (p : Configuration K) :
    projection p = projection (standard K) := by
  obtain ⟨g, hg, _⟩ := existsUnique_normalizing_pgl p
  change Quotient.mk _ p = Quotient.mk _ (standard K)
  apply Quotient.sound
  refine ⟨g⁻¹, ?_⟩
  change g⁻¹ • standard K = p
  rw [← hg, inv_smul_smul]

instance : Unique (OrbitQuotient K) where
  default := projection (standard K)
  uniq q := Quotient.inductionOn q projection_eq_standard

/-- The actual orbit quotient is equivalent to a singleton by the normalization theorem. -/
def quotientEquivPUnit : OrbitQuotient K ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := projection (standard K)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

end WP.Geometry.ProjectiveTriple
