import Papers.WP.Proof.Geometry.ProjectiveQuadruple
import Mathlib.Logic.Equiv.Fin.Basic

/-! The genuine PGL₂ quotient of any finite ordered configuration with at least
three labels. The first three labels normalize to infinity, zero and one; the
remaining labels form an injective tuple in the twice-punctured affine field.
No compactification or intersection-theoretic realization is asserted. -/

noncomputable section
namespace WP.Geometry.ProjectiveConfiguration

open Matrix OnePoint
variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

abbrev Configuration (K : Type*) (n : ℕ) := Fin (3 + n) ↪ OnePoint K
abbrev Parameter (K : Type*) [Field K] (n : ℕ) := Fin n ↪ ProjectiveQuadruple.Parameter K

def firstTriple (p : Configuration K n) : ProjectiveTriple.Configuration K :=
  (Fin.castAddEmb n).trans p

omit [Field K] [DecidableEq K] in
@[simp] theorem firstTriple_apply (p : Configuration K n) (i : Fin 3) :
    firstTriple p i = p (Fin.castAdd n i) := rfl

@[simp] theorem firstTriple_smul (g : ProjGenLinGroup (Fin 2) K)
    (p : Configuration K n) : firstTriple (g • p) = g • firstTriple p := rfl

def normalizer (p : Configuration K n) : ProjGenLinGroup (Fin 2) K :=
  Classical.choose (ProjectiveTriple.existsUnique_normalizing_pgl (firstTriple p))

theorem normalizer_spec (p : Configuration K n) :
    normalizer p • firstTriple p = ProjectiveTriple.standard K :=
  (Classical.choose_spec (ProjectiveTriple.existsUnique_normalizing_pgl (firstTriple p))).1

def normalized (p : Configuration K n) : Configuration K n := normalizer p • p

@[simp] theorem normalized_first (p : Configuration K n) (i : Fin 3) :
    normalized p (Fin.castAdd n i) = ProjectiveTriple.standard K i :=
  congrArg (fun q : ProjectiveTriple.Configuration K => q i) (normalizer_spec p)

theorem normalizer_smul_mul (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K n) :
    normalizer (g • p) * g = normalizer p := by
  apply ProjectiveTriple.normalizing_pgl_unique (firstTriple p)
  · rw [mul_smul, ← firstTriple_smul, normalizer_spec]
  · exact normalizer_spec p

@[simp] theorem normalized_smul (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K n) :
    normalized (g • p) = normalized p := by
  change normalizer (g • p) • (g • p) = normalizer p • p
  rw [← mul_smul, normalizer_smul_mul]

theorem smul_eq_self_iff (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K n) :
    g • p = p ↔ g = 1 := by
  constructor
  · intro h
    apply (ProjectiveTriple.smul_eq_self_iff g (firstTriple p)).mp
    simpa only [firstTriple_smul] using congrArg firstTriple h
  · rintro rfl
    exact one_smul _ _

/-- Restriction to the first three labels and one arbitrary remaining label. -/
def fourLabels (i : Fin n) : Fin 4 ↪ Fin (3 + n) where
  toFun := ![Fin.castAdd n 0, Fin.castAdd n 1, Fin.castAdd n 2, Fin.natAdd 3 i]
  inj' := by
    intro a b h
    have hv := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> first | rfl | (dsimp [Fin.castAdd, Fin.natAdd] at hv; omega)

def quadruple (p : Configuration K n) (i : Fin n) : ProjectiveQuadruple.Configuration K :=
  (fourLabels i).trans p

omit [Field K] [DecidableEq K] in
@[simp] theorem quadruple_firstTriple (p : Configuration K n) (i : Fin n) :
    ProjectiveQuadruple.firstTriple (quadruple p i) = firstTriple p := by
  ext j
  fin_cases j <;> rfl

@[simp] theorem quadruple_normalizer (p : Configuration K n) (i : Fin n) :
    ProjectiveQuadruple.normalizer (quadruple p i) = normalizer p := by
  simp [ProjectiveQuadruple.normalizer, normalizer]

theorem coe_crossRatio_quadruple (p : Configuration K n) (i : Fin n) :
    ((ProjectiveQuadruple.crossRatio (quadruple p i)).val : OnePoint K) =
      normalized p (Fin.natAdd 3 i) := by
  change ((ProjectiveQuadruple.crossRatioValue (quadruple p i) : K) : OnePoint K) = _
  rw [ProjectiveQuadruple.coe_crossRatioValue]
  change (ProjectiveQuadruple.normalizer (quadruple p i)) • p (Fin.natAdd 3 i) = _
  rw [quadruple_normalizer]
  rfl

/-- The remaining normalized points, retaining every label and distinctness. -/
def coordinates (p : Configuration K n) : Parameter K n where
  toFun i := ProjectiveQuadruple.crossRatio (quadruple p i)
  inj' := by
    intro i j h
    dsimp only at h
    have he : normalized p (Fin.natAdd 3 i) = normalized p (Fin.natAdd 3 j) := by
      rw [← coe_crossRatio_quadruple, ← coe_crossRatio_quadruple, h]
    exact (Fin.natAddEmb 3).injective ((normalized p).injective he)

@[simp] theorem coe_coordinates (p : Configuration K n) (i : Fin n) :
    ((coordinates p i).val : OnePoint K) = normalized p (Fin.natAdd 3 i) :=
  coe_crossRatio_quadruple p i

@[simp] theorem coordinates_smul (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K n) :
    coordinates (g • p) = coordinates p := by
  ext i
  apply OnePoint.coe_injective
  change ((coordinates (g • p) i).val : OnePoint K) = ((coordinates p i).val : OnePoint K)
  rw [coe_coordinates, coe_coordinates, normalized_smul]

def canonicalSum (z : Parameter K n) : Fin 3 ⊕ Fin n ↪ OnePoint K where
  toFun := Sum.elim (ProjectiveTriple.standard K) (fun i => ((z i).val : OnePoint K))
  inj' := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl ((ProjectiveTriple.standard K).injective h)
      | inr j =>
        have h0 := (z j).property.1
        have h1 := (z j).property.2
        fin_cases i
        · exact (OnePoint.coe_ne_infty (z j).val h.symm).elim
        · exact (h0 (OnePoint.coe_injective h.symm)).elim
        · exact (h1 (OnePoint.coe_injective h.symm)).elim
    | inr i =>
      cases j with
      | inl j =>
        have h0 := (z i).property.1
        have h1 := (z i).property.2
        fin_cases j
        · exact (OnePoint.coe_ne_infty (z i).val h).elim
        · exact (h0 (OnePoint.coe_injective h)).elim
        · exact (h1 (OnePoint.coe_injective h)).elim
      | inr j =>
        apply congrArg Sum.inr
        apply z.injective
        apply Subtype.ext
        exact OnePoint.coe_injective h

/-- The actual normalized configuration with prescribed remaining labels. -/
def canonical (z : Parameter K n) : Configuration K n :=
  finSumFinEquiv.symm.toEmbedding.trans (canonicalSum z)

omit [DecidableEq K] in
@[simp] theorem canonical_first (z : Parameter K n) (i : Fin 3) :
    canonical z (Fin.castAdd n i) = ProjectiveTriple.standard K i := by
  change canonicalSum z (finSumFinEquiv.symm (Fin.castAdd n i)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

omit [DecidableEq K] in
@[simp] theorem canonical_tail (z : Parameter K n) (i : Fin n) :
    canonical z (Fin.natAdd 3 i) = ((z i).val : OnePoint K) := by
  change canonicalSum z (finSumFinEquiv.symm (Fin.natAdd 3 i)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

omit [DecidableEq K] in
@[simp] theorem firstTriple_canonical (z : Parameter K n) :
    firstTriple (canonical z) = ProjectiveTriple.standard K := by
  ext i
  exact canonical_first z i

@[simp] theorem normalizer_canonical (z : Parameter K n) : normalizer (canonical z) = 1 := by
  apply ProjectiveTriple.normalizing_pgl_unique (firstTriple (canonical z))
  · exact normalizer_spec (canonical z)
  · simp

@[simp] theorem coordinates_canonical (z : Parameter K n) : coordinates (canonical z) = z := by
  ext i
  apply OnePoint.coe_injective
  change ((coordinates (canonical z) i).val : OnePoint K) = ((z i).val : OnePoint K)
  rw [coe_coordinates]
  simp [normalized]

theorem normalized_eq_canonical (p : Configuration K n) :
    normalized p = canonical (coordinates p) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [normalized_first, canonical_first]
  · rw [canonical_tail, coe_coordinates]

theorem coordinates_eq_iff (p q : Configuration K n) :
    coordinates p = coordinates q ↔ ∃ g : ProjGenLinGroup (Fin 2) K, g • p = q := by
  constructor
  · intro h
    refine ⟨(normalizer q)⁻¹ * normalizer p, ?_⟩
    rw [mul_smul]
    change (normalizer q)⁻¹ • normalized p = q
    rw [normalized_eq_canonical, h, ← normalized_eq_canonical]
    exact inv_smul_smul (normalizer q) q
  · rintro ⟨g, rfl⟩
    exact (coordinates_smul g p).symm

def OrbitQuotient (K : Type*) [Field K] [DecidableEq K] (n : ℕ) :=
  MulAction.orbitRel.Quotient (ProjGenLinGroup (Fin 2) K) (Configuration K n)

def projection (p : Configuration K n) : OrbitQuotient K n :=
  Quotient.mk (MulAction.orbitRel (ProjGenLinGroup (Fin 2) K) (Configuration K n)) p

theorem projection_surjective : Function.Surjective (projection (K := K) (n := n)) :=
  Quotient.mk_surjective

theorem projection_eq_iff (p q : Configuration K n) :
    projection p = projection q ↔ ∃ g : ProjGenLinGroup (Fin 2) K, g • p = q := by
  change Quotient.mk _ p = Quotient.mk _ q ↔ _
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

def quotientCoordinates : OrbitQuotient K n → Parameter K n :=
  Quotient.lift coordinates (by
    intro p q h
    apply (coordinates_eq_iff p q).mpr
    exact (projection_eq_iff p q).mp (Quotient.sound h))

@[simp] theorem quotientCoordinates_projection (p : Configuration K n) :
    quotientCoordinates (projection p) = coordinates p := rfl

def quotientEquivParameter : OrbitQuotient K n ≃ Parameter K n where
  toFun := quotientCoordinates
  invFun z := projection (canonical z)
  left_inv q := Quotient.inductionOn q (fun p => by
    apply (projection_eq_iff _ _).mpr
    apply (coordinates_eq_iff _ _).mp
    exact coordinates_canonical (coordinates p))
  right_inv := coordinates_canonical

omit [Field K] [DecidableEq K] in
@[simp] theorem quadruple_one (p : Configuration K 1) : quadruple p 0 = p := by
  ext i
  fin_cases i <;> rfl

theorem coordinates_one (p : Configuration K 1) :
    coordinates p 0 = ProjectiveQuadruple.crossRatio p := by
  change ProjectiveQuadruple.crossRatio (quadruple p 0) = _
  rw [quadruple_one]

theorem quotientCoordinates_one (q : OrbitQuotient K 1) :
    quotientCoordinates q 0 = ProjectiveQuadruple.quotientCrossRatio q :=
  Quotient.inductionOn q (fun p => coordinates_one p)


end WP.Geometry.ProjectiveConfiguration
