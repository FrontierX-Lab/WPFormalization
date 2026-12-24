import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjDenominators

/-! Global homogeneous fraction evaluation on the full original
nonvanishing open of one section, using the original structure sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ}
  (s : actualZariskiLinePowerSections O u d)

local notation "A" => actualZariskiLineSectionRing O u
local notation "G" => actualZariskiLineSectionRing_grade O u

private def denominator : A := actualZariskiLineSectionRing_gradeInclusion O u d s
private abbrev B := Away G (denominator O u (d := d) s)
private abbrev D (i : ι) := actualZariskiLinePowerSections_chartOpen O u (d := d) s i
private abbrev W := actualZariskiLinePowerSections_nonvanishing O u (d := d) s
private abbrev ground (U : X.Opens) : CommRingCat := Γ(X, U)
private abbrev res {V U : X.Opens} (h : U ≤ V) : ground V →+* ground U :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem subsetW (i : ι) : D O u s i ≤ W O u s := le_iSup (D O u s) i
private abbrev evalOn (i : ι) : B O u s →+* ground (D O u s i) :=
  actualZariskiLineSectionProj_chartEval O u (d := d) s i

private theorem compat (x : B O u s) :
    TopCat.Presheaf.IsCompatible X.presheaf (D O u s) (fun i => evalOn O u s i x) := by
  intro i j
  exact DFunLike.congr_fun
    (actualZariskiLineSectionProj_chartEval_overlap O u (d := d) s i j inf_le_left inf_le_right) x

private theorem exists_unique_eval (x : B O u s) :
    ∃! a : ground (W O u s), ∀ i, res (subsetW O u s i) a = evalOn O u s i x :=
  X.sheaf.existsUnique_gluing' (D O u s) (W O u s)
    (fun i => homOfLE (subsetW O u s i)) le_rfl (fun i => evalOn O u s i x) (compat O u s x)

private def evalValue (x : B O u s) : ground (W O u s) :=
  Classical.choose (exists_unique_eval O u s x)

private theorem evalValue_on (x : B O u s) (i : ι) :
    res (subsetW O u s i) (evalValue O u s x) = evalOn O u s i x :=
  (Classical.choose_spec (exists_unique_eval O u s x)).1 i

private theorem on_ext {a b : ground (W O u s)}
    (h : ∀ i, res (subsetW O u s i) a = res (subsetW O u s i) b) : a = b :=
  X.sheaf.eq_of_locally_eq' (D O u s) (W O u s) (fun i => homOfLE (subsetW O u s i)) le_rfl a b h

/-- The homogeneous localization evaluates in the actual function ring
of the whole original nonvanishing open. -/
def actualZariskiLineSectionProj_globalEval : B O u s →+* ground (W O u s) where
  toFun := evalValue O u s
  map_zero' := on_ext O u s fun i => by rw [evalValue_on, map_zero, map_zero]
  map_one' := on_ext O u s fun i => by rw [evalValue_on, map_one, map_one]
  map_add' x y := on_ext O u s fun i => by
    rw [evalValue_on, map_add, map_add, evalValue_on, evalValue_on]
  map_mul' x y := on_ext O u s fun i => by
    rw [evalValue_on, map_mul, map_mul, evalValue_on, evalValue_on]

/-- The evaluation restricts to the exact fraction calculation in
the original frame on every genuine chart. -/
theorem actualZariskiLineSectionProj_globalEval_chart (x : B O u s) (i : ι) :
    res (subsetW O u s i) (actualZariskiLineSectionProj_globalEval O u s x) = evalOn O u s i x :=
  evalValue_on O u s x i

private abbrev C (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev J (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private theorem subsetC (i : ι) : D O u s i ≤ C O i := X.basicOpen_le (f := s.val i)

private abbrev evaluateRingOn (i : ι) : A →+* ground (D O u s i) :=
  actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i

private theorem evaluateRingOn_grade {m : ℕ} (a : actualZariskiLinePowerSections O u m)
    (i : ι) :
    evaluateRingOn O u s i (actualZariskiLineSectionRing_gradeInclusion O u m a) =
      res (subsetC O u s i) (a.val i) := by
  change res (subsetC O u s i) (actualZariskiLineSectionRing_chart O u i
    (DirectSum.of (actualZariskiLinePowerSections O u) m a)) = _
  rw [actualZariskiLineSectionRing_chart_of]

private theorem unit_on (i : ι) : IsUnit (evaluateRingOn O u s i (denominator O u (d := d) s)) := by
  change IsUnit (evaluateRingOn O u s i (actualZariskiLineSectionRing_gradeInclusion O u d s))
  rw [evaluateRingOn_grade]
  exact X.toRingedSpace.isUnit_res_basicOpen (s.val i)

/-- Every actual function on the original nonvanishing open of a finite
affine frame cover is the evaluation of a genuine homogeneous fraction. -/
theorem actualZariskiLineSectionProj_globalEval_surjective [Finite ι]
    (hAffine : ∀ i, IsAffineOpen (C O i)) (hOverlap : ∀ i j, IsAffineOpen (J O i j))
    (hu : ∀ i j, IsUnit (u i j)) :
    Function.Surjective (actualZariskiLineSectionProj_globalEval O u (d := d) s) := by
  intro r
  obtain ⟨k,a,ha⟩ := actualZariskiLineSectionProj_exists_global_numerator O u (d := d) s
    hAffine hOverlap hu r
  let numerator := actualZariskiLineSectionRing_gradeInclusion O u (k • d) a
  have hs : denominator O u (d := d) s ∈ G d := ⟨s, rfl⟩
  have hNum : numerator ∈ G (k • d) := ⟨a, rfl⟩
  refine ⟨Away.mk G hs k numerator hNum, on_ext O u (d := d) s fun i => ?_⟩
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (unit_on O u (d := d) s i)
  rw [actualZariskiLineSectionProj_globalEval_chart]
  calc
    evalOn O u s i (Away.mk G hs k numerator hNum) =
        evaluateRingOn O u s i numerator * v ^ k :=
      actualZariskiLineSectionProj_chartEval_mk O u (d := d) s i k numerator hNum v hv
    _ = res (subsetW O u s i) r := by
      have hNum' : evaluateRingOn O u s i numerator =
          (evaluateRingOn O u s i (denominator O u (d := d) s)) ^ k *
            res (subsetW O u s i) r := by
        rw [show numerator = actualZariskiLineSectionRing_gradeInclusion O u (k • d) a from rfl,
          evaluateRingOn_grade,
          show denominator O u (d := d) s =
            actualZariskiLineSectionRing_gradeInclusion O u d s from rfl,
          evaluateRingOn_grade]
        exact ha i
      rw [hNum', mul_assoc, mul_comm (res (subsetW O u s i) r), ← mul_assoc, ← mul_pow,
        hv, one_pow, one_mul]

/-- A genuine homogeneous fraction vanishes if its evaluations in the
actual finite affine frames on the nonvanishing open all vanish. -/
theorem actualZariskiLineSectionProj_globalEval_injective [Finite ι]
    (hAffine : ∀ i, IsAffineOpen (C O i)) :
    Function.Injective (actualZariskiLineSectionProj_globalEval O u (d := d) s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let z := denominator O u (d := d) s
  have hs : z ∈ G d := ⟨s, rfl⟩
  obtain ⟨k,a,ha,rfl⟩ := Away.mk_surjective G hs x
  obtain ⟨b,rfl⟩ := ha
  let a := actualZariskiLineSectionRing_gradeInclusion O u (k • d) b
  have hLocal (i : ι) : ∃ m : ℕ, s.val i ^ m * b.val i = 0 := by
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (unit_on O u (d := d) s i)
    have hFrac : evaluateRingOn O u s i a * v ^ k = 0 := by
      calc
        _ = evalOn O u s i
            (Away.mk G hs k a (show a ∈ G (k • d) from ⟨b, rfl⟩)) :=
          (actualZariskiLineSectionProj_chartEval_mk O u (d := d) s i k a ⟨b, rfl⟩ v hv).symm
        _ = _ := by
          rw [← actualZariskiLineSectionProj_globalEval_chart, hx, map_zero]
    have hEval : evaluateRingOn O u s i a = 0 := by
      calc
        _ = (evaluateRingOn O u s i z * v) ^ k * evaluateRingOn O u s i a := by
          rw [hv, one_pow, one_mul]
        _ = (evaluateRingOn O u s i z) ^ k * (evaluateRingOn O u s i a * v ^ k) := by
          rw [mul_pow]
          ac_rfl
        _ = _ := by rw [hFrac, mul_zero]
    change evaluateRingOn O u s i (actualZariskiLineSectionRing_gradeInclusion O u (k • d) b) =
      0 at hEval
    rw [evaluateRingOn_grade] at hEval
    have hz : res (subsetC O u s i) (b.val i) = res (subsetC O u s i) 0 :=
      hEval.trans (map_zero _).symm
    obtain ⟨m,hm⟩ := ((hAffine i).isLocalization_basicOpen (s.val i)).exists_of_eq (s.val i) hz
    exact ⟨m, hm.trans (mul_zero _)⟩
  choose m hm using hLocal
  let := Fintype.ofFinite ι
  let N : ℕ := Finset.univ.sup m
  have hPower (i : ι) : s.val i ^ N * b.val i = 0 := by
    have hle : m i ≤ N := Finset.le_sup (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hm, mul_zero]
  have hProd : z ^ N * a = 0 := by
    have mem : z ^ N * a ∈ G (N • d + k • d) :=
      SetLike.mul_mem_graded (SetLike.pow_mem_graded N hs) (show a ∈ G (k • d) from ⟨b,rfl⟩)
    obtain ⟨c,hc⟩ := mem
    have hc0 : c = 0 := by
      apply Subtype.ext
      funext i
      have eq := congrArg (actualZariskiLineSectionRing_chart O u i) hc
      change actualZariskiLineSectionRing_chart O u i
          (DirectSum.of (actualZariskiLinePowerSections O u) (N • d + k • d) c) =
        actualZariskiLineSectionRing_chart O u i (z ^ N * a) at eq
      rw [actualZariskiLineSectionRing_chart_of, map_mul, map_pow] at eq
      change c.val i =
        actualZariskiLineSectionRing_chart O u i
          (DirectSum.of (actualZariskiLinePowerSections O u) d s) ^ N *
        actualZariskiLineSectionRing_chart O u i
          (DirectSum.of (actualZariskiLinePowerSections O u) (k • d) b) at eq
      rw [actualZariskiLineSectionRing_chart_of, actualZariskiLineSectionRing_chart_of] at eq
      exact eq.trans (hPower i)
    rw [← hc, hc0, map_zero]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨z ^ N, N, rfl⟩, hProd⟩

/-- Over an actual finite affine frame cover with affine overlaps,
the homogeneous localization is exactly the original function ring. -/
def actualZariskiLineSectionProj_globalEvalIso [Finite ι]
    (hAffine : ∀ i, IsAffineOpen (C O i)) (hOverlap : ∀ i j, IsAffineOpen (J O i j))
    (hu : ∀ i j, IsUnit (u i j)) : B O u s ≃+* ground (W O u s) :=
  RingEquiv.ofBijective (actualZariskiLineSectionProj_globalEval O u (d := d) s)
    ⟨actualZariskiLineSectionProj_globalEval_injective O u (d := d) s hAffine,
      actualZariskiLineSectionProj_globalEval_surjective O u (d := d) s hAffine hOverlap hu⟩

end WP.AlgebraicGeometry
