import Math.Geometry.ProjectiveTriple

/-!
# Four labeled projective points and their actual orbit quotient

The carrier is the genuine configuration space `Fin 4 ↪ OnePoint K`, with the
PGL₂ action from `ProjectiveTriple`. Its orbit quotient is identified with
`K \ {0,1}` by the unique normalization of the first three labels to infinity,
zero and one. This is an algebraic set-level statement, not a compactified
Deligne--Mumford stack or any intersection-theoretic realization.
-/

noncomputable section
namespace WP.Geometry.ProjectiveQuadruple

open Matrix OnePoint
variable {K : Type*} [Field K] [DecidableEq K]

abbrev Configuration (K : Type*) := Fin 4 ↪ OnePoint K
abbrev Parameter (K : Type*) [Field K] := {z : K // z ≠ 0 ∧ z ≠ 1}

/-- The first three labeled points of the actual configuration. -/
def firstTriple (p : Configuration K) : ProjectiveTriple.Configuration K :=
  (Fin.castLEEmb (by decide : 3 ≤ 4)).trans p

omit [Field K] [DecidableEq K] in
@[simp] theorem firstTriple_apply (p : Configuration K) (i : Fin 3) :
    firstTriple p i = p (Fin.castLE (by decide : 3 ≤ 4) i) := rfl

@[simp] theorem firstTriple_smul (g : ProjGenLinGroup (Fin 2) K)
    (p : Configuration K) : firstTriple (g • p) = g • firstTriple p := rfl

/-- The unique PGL₂ transformation normalizing the first three labels. -/
def normalizer (p : Configuration K) : ProjGenLinGroup (Fin 2) K :=
  Classical.choose (ProjectiveTriple.existsUnique_normalizing_pgl (firstTriple p))

theorem normalizer_spec (p : Configuration K) :
    normalizer p • firstTriple p = ProjectiveTriple.standard K :=
  (Classical.choose_spec (ProjectiveTriple.existsUnique_normalizing_pgl (firstTriple p))).1

def normalized (p : Configuration K) : Configuration K := normalizer p • p

theorem normalized_firstTriple (p : Configuration K) :
    firstTriple (normalized p) = ProjectiveTriple.standard K := normalizer_spec p

@[simp] theorem normalized_zero (p : Configuration K) : normalized p 0 = ∞ := by
  exact congrArg (fun q : ProjectiveTriple.Configuration K => q 0) (normalized_firstTriple p)

@[simp] theorem normalized_one (p : Configuration K) :
    normalized p 1 = ((0 : K) : OnePoint K) := by
  exact congrArg (fun q : ProjectiveTriple.Configuration K => q 1) (normalized_firstTriple p)

@[simp] theorem normalized_two (p : Configuration K) :
    normalized p 2 = ((1 : K) : OnePoint K) := by
  exact congrArg (fun q : ProjectiveTriple.Configuration K => q 2) (normalized_firstTriple p)

theorem normalized_last_ne_infty (p : Configuration K) : normalized p 3 ≠ ∞ := by
  rw [← normalized_zero p]
  exact fun h => (by decide : (3 : Fin 4) ≠ 0) ((normalized p).injective h)

/-- Cross-ratio convention: the fourth coordinate after sending labels 0,1,2
to infinity, zero and one. -/
def crossRatioValue (p : Configuration K) : K :=
  Classical.choose (OnePoint.ne_infty_iff_exists.mp (normalized_last_ne_infty p))

@[simp] theorem coe_crossRatioValue (p : Configuration K) :
    ((crossRatioValue p : K) : OnePoint K) = normalized p 3 :=
  Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp (normalized_last_ne_infty p))

theorem crossRatioValue_ne_zero (p : Configuration K) : crossRatioValue p ≠ 0 := by
  intro h
  have he : normalized p 3 = normalized p 1 := by
    rw [← coe_crossRatioValue, h, normalized_one]
  exact (by decide : (3 : Fin 4) ≠ 1) ((normalized p).injective he)

theorem crossRatioValue_ne_one (p : Configuration K) : crossRatioValue p ≠ 1 := by
  intro h
  have he : normalized p 3 = normalized p 2 := by
    rw [← coe_crossRatioValue, h, normalized_two]
  exact (by decide : (3 : Fin 4) ≠ 2) ((normalized p).injective he)

def crossRatio (p : Configuration K) : Parameter K :=
  ⟨crossRatioValue p, crossRatioValue_ne_zero p, crossRatioValue_ne_one p⟩

/-- The genuine four-point configuration `(∞,0,1,λ)`. -/
def canonical (z : Parameter K) : Configuration K where
  toFun := ![∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K), (z.val : OnePoint K)]
  inj' := by
    intro i j h
    have h0 := z.property.1
    have h1 := z.property.2
    fin_cases i <;> fin_cases j <;> simp_all

omit [DecidableEq K] in
@[simp] theorem canonical_zero (z : Parameter K) : canonical z 0 = ∞ := rfl
omit [DecidableEq K] in
@[simp] theorem canonical_one (z : Parameter K) : canonical z 1 = ((0 : K) : OnePoint K) := rfl
omit [DecidableEq K] in
@[simp] theorem canonical_two (z : Parameter K) : canonical z 2 = ((1 : K) : OnePoint K) := rfl
omit [DecidableEq K] in
@[simp] theorem canonical_three (z : Parameter K) : canonical z 3 = (z.val : OnePoint K) := rfl

theorem normalized_eq_canonical (p : Configuration K) :
    normalized p = canonical (crossRatio p) := by
  ext i
  fin_cases i
  · exact normalized_zero p
  · exact normalized_one p
  · exact normalized_two p
  · exact (coe_crossRatioValue p).symm

theorem normalizer_smul_mul (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K) :
    normalizer (g • p) * g = normalizer p := by
  apply ProjectiveTriple.normalizing_pgl_unique (firstTriple p)
  · rw [mul_smul, ← firstTriple_smul, normalizer_spec]
  · exact normalizer_spec p

/-- Four labeled distinct projective points have no nontrivial PGL₂ stabilizer. -/
theorem smul_eq_self_iff (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K) :
    g • p = p ↔ g = 1 := by
  constructor
  · intro h
    apply (ProjectiveTriple.smul_eq_self_iff g (firstTriple p)).mp
    simpa only [firstTriple_smul] using congrArg firstTriple h
  · rintro rfl
    exact one_smul _ _

@[simp] theorem normalized_smul (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K) :
    normalized (g • p) = normalized p := by
  change normalizer (g • p) • (g • p) = normalizer p • p
  rw [← mul_smul, normalizer_smul_mul]

@[simp] theorem crossRatio_smul (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K) :
    crossRatio (g • p) = crossRatio p := by
  apply Subtype.ext
  apply OnePoint.coe_injective
  change ((crossRatioValue (g • p) : K) : OnePoint K) = ((crossRatioValue p : K) : OnePoint K)
  rw [coe_crossRatioValue, coe_crossRatioValue, normalized_smul]

omit [DecidableEq K] in
@[simp] theorem firstTriple_canonical (z : Parameter K) :
    firstTriple (canonical z) = ProjectiveTriple.standard K := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem normalizer_canonical (z : Parameter K) : normalizer (canonical z) = 1 := by
  apply ProjectiveTriple.normalizing_pgl_unique (firstTriple (canonical z))
  · exact normalizer_spec (canonical z)
  · simp

@[simp] theorem crossRatio_canonical (z : Parameter K) : crossRatio (canonical z) = z := by
  apply Subtype.ext
  apply OnePoint.coe_injective
  change ((crossRatioValue (canonical z) : K) : OnePoint K) = (z.val : OnePoint K)
  rw [coe_crossRatioValue]
  simp [normalized]

/-- The complete invariant statement for actual projective group orbits. -/
theorem crossRatio_eq_iff (p q : Configuration K) :
    crossRatio p = crossRatio q ↔ ∃ g : ProjGenLinGroup (Fin 2) K, g • p = q := by
  constructor
  · intro h
    refine ⟨(normalizer q)⁻¹ * normalizer p, ?_⟩
    rw [mul_smul]
    change (normalizer q)⁻¹ • normalized p = q
    rw [normalized_eq_canonical, h, ← normalized_eq_canonical]
    exact inv_smul_smul (normalizer q) q
  · rintro ⟨g, rfl⟩
    exact (crossRatio_smul g p).symm

/-- Quotient by the actual PGL₂ orbit equivalence relation. -/
def OrbitQuotient (K : Type*) [Field K] [DecidableEq K] :=
  MulAction.orbitRel.Quotient (ProjGenLinGroup (Fin 2) K) (Configuration K)

def projection (p : Configuration K) : OrbitQuotient K :=
  Quotient.mk (MulAction.orbitRel (ProjGenLinGroup (Fin 2) K) (Configuration K)) p

theorem projection_surjective : Function.Surjective (projection (K := K)) :=
  Quotient.mk_surjective

theorem projection_eq_iff (p q : Configuration K) :
    projection p = projection q ↔ ∃ g : ProjGenLinGroup (Fin 2) K, g • p = q := by
  change Quotient.mk _ p = Quotient.mk _ q ↔ _
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

def quotientCrossRatio : OrbitQuotient K → Parameter K :=
  Quotient.lift crossRatio (by
    intro p q h
    apply (crossRatio_eq_iff p q).mpr
    exact (projection_eq_iff p q).mp (Quotient.sound h))

@[simp] theorem quotientCrossRatio_projection (p : Configuration K) :
    quotientCrossRatio (projection p) = crossRatio p := rfl

/-- The actual four-point orbit quotient is precisely the twice-punctured affine line. -/
def quotientEquivParameter : OrbitQuotient K ≃ Parameter K where
  toFun := quotientCrossRatio
  invFun z := projection (canonical z)
  left_inv q := Quotient.inductionOn q (fun p => by
    apply (projection_eq_iff _ _).mpr
    apply (crossRatio_eq_iff _ _).mp
    exact crossRatio_canonical (crossRatio p))
  right_inv := crossRatio_canonical


end WP.Geometry.ProjectiveQuadruple
