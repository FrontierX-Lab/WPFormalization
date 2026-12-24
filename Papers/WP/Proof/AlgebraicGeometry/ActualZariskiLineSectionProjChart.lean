import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingGrading
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! Evaluation of a genuine section ring on its original trivializing
charts, and of homogeneous fractions on the associated nonvanishing opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev window (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev overlap (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
local notation "Grade" => actualZariskiLinePowerSections O u
local notation "A" => actualZariskiLineSectionRing O u
local notation "G" => actualZariskiLineSectionRing_grade O u

private abbrev localFunctionRing (U : X.Opens) : CommRingCat := Γ(X, U)

private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Reading all homogeneous terms in one original frame gives the
structure-sheaf coefficient homomorphism on that chart. -/
def actualZariskiLineSectionRing_chart (i : ι) : A →+* Γ(X, window O i) :=
  DirectSum.toSemiring (fun n =>
    { toFun := fun a : Grade n => a.val i
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
    (Int.cast_one) (fun _ _ => rfl)

/-- On every homogeneous summand the chart map reads the exact
coefficient of the actual section in its original frame. -/
theorem actualZariskiLineSectionRing_chart_of (i : ι) (n : ℕ) (a : Grade n) :
    actualZariskiLineSectionRing_chart O u i (DirectSum.of Grade n a) = a.val i :=
  DirectSum.toSemiring_of _ _ _ n a

/-- The original structural scalars restrict to the original chart
as sections of the structure sheaf. -/
theorem actualZariskiLineSectionRing_chart_structureMap (i : ι) (r : Γ(X, ⊤)) :
    actualZariskiLineSectionRing_chart O u i (actualZariskiLineSectionRing_structureMap O u r) =
      res (inf_le_left : window O i ≤ ⊤) r := by
  change actualZariskiLineSectionRing_chart O u i (DirectSum.of Grade 0 _) = _
  rw [actualZariskiLineSectionRing_chart_of]
  rfl

private abbrev coeff {d : ℕ} (a : Grade d) (i : ι) : Γ(X, window O i) := a.val i

variable {d : ℕ}

/-- The actual original open where the coefficient of the chosen
homogeneous section is a unit in its original local frame. -/
def actualZariskiLinePowerSections_chartOpen (s : Grade d) (i : ι) : X.Opens :=
  X.basicOpen (U := window O i) (coeff O u (d := d) s i)

private theorem chartOpen_le (s : Grade d) (i : ι) :
    actualZariskiLinePowerSections_chartOpen O u (d := d) s i ≤ window O i :=
  X.basicOpen_le (f := coeff O u (d := d) s i)

/-- Unit transition coefficients identify the original nonvanishing
opens throughout an actual chart overlap. -/
theorem actualZariskiLinePowerSections_chartOpen_overlap (s : Grade d) (i j : ι)
    (hu : IsUnit (u i j)) :
    overlap O i j ⊓ actualZariskiLinePowerSections_chartOpen O u (d := d) s i =
      overlap O i j ⊓ actualZariskiLinePowerSections_chartOpen O u (d := d) s j := by
  let l : overlap O i j ≤ window O i := inf_le_inf_left _ inf_le_left
  let r : overlap O i j ≤ window O j := inf_le_inf_left _ inf_le_right
  let t : overlap O i j ≤ O i ⊓ O j := inf_le_right
  change overlap O i j ⊓ X.basicOpen (U := window O i) (coeff O u (d := d) s i) =
    overlap O i j ⊓ X.basicOpen (U := window O j) (coeff O u (d := d) s j)
  rw [← X.basicOpen_res (f := coeff O u (d := d) s i) (homOfLE l).op,
    ← X.basicOpen_res (f := coeff O u (d := d) s j) (homOfLE r).op]
  have hs : res l (coeff O u (d := d) s i) =
      res t (u i j ^ d) * res r (coeff O u (d := d) s j) := s.property i j
  change X.basicOpen (U := overlap O i j) (res l (coeff O u (d := d) s i)) =
    X.basicOpen (U := overlap O i j) (res r (coeff O u (d := d) s j))
  rw [hs, X.basicOpen_mul, X.basicOpen_of_isUnit ((hu.pow d).map (res t)),
    inf_eq_right.mpr (X.basicOpen_le _)]

/-- Restricting chart evaluation to the original nonvanishing open
makes the exact original denominator invertible. -/
def actualZariskiLineSectionRing_chartOpenEval (s : Grade d) (i : ι) :
    A →+* localFunctionRing (actualZariskiLinePowerSections_chartOpen O u (d := d) s i) :=
  (res (chartOpen_le O u (d := d) s i)).comp (actualZariskiLineSectionRing_chart O u i)

private theorem chartOpenEval_isUnit (s : Grade d) (i : ι) :
    IsUnit (actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i
      (DirectSum.of Grade d s : A)) := by
  change IsUnit (res (chartOpen_le O u (d := d) s i)
    (actualZariskiLineSectionRing_chart O u i (DirectSum.of Grade d s)))
  rw [actualZariskiLineSectionRing_chart_of]
  exact X.toRingedSpace.isUnit_res_basicOpen (coeff O u (d := d) s i)

private def denominator (s : Grade d) : A :=
  actualZariskiLineSectionRing_gradeInclusion O u d s

private theorem denominator_mem (s : Grade d) : denominator O u s ∈ G d :=
  ⟨s, rfl⟩

private theorem denominator_isUnit (s : Grade d) (i : ι) :
    IsUnit (actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i
      (denominator O u (d := d) s)) :=
  chartOpenEval_isUnit O u (d := d) s i

/-- Actual degree-zero homogeneous fractions evaluate in the structure
sheaf on the original nonvanishing open of the chosen section. -/
def actualZariskiLineSectionProj_chartEval (s : Grade d) (i : ι) :
    Away G (denominator O u (d := d) s) →+*
      localFunctionRing (actualZariskiLinePowerSections_chartOpen O u (d := d) s i) :=
  (Localization.awayLift (actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i)
    (denominator O u (d := d) s) (denominator_isUnit O u (d := d) s i)).comp
      (algebraMap (Away G (denominator O u (d := d) s))
        (Localization.Away (denominator O u (d := d) s)))

private theorem res_comp {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (a : Γ(X, U)) :
    res k (res h a) = res (k.trans h) a := by
  change (X.presheaf.map (homOfLE k).op) ((X.presheaf.map (homOfLE h).op) a) =
    (X.presheaf.map (homOfLE (k.trans h)).op) a
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem chart_coefficient_overlap {m : ℕ} (a : Grade m) (i j : ι)
    {W : X.Opens} (hw : W ≤ overlap O i j) :
    res (hw.trans (inf_le_inf_left _ inf_le_left : overlap O i j ≤ window O i))
        (coeff O u a i) =
      res (hw.trans (inf_le_right : overlap O i j ≤ O i ⊓ O j)) (u i j) ^ m *
        res (hw.trans (inf_le_inf_left _ inf_le_right : overlap O i j ≤ window O j))
          (coeff O u a j) := by
  let l : overlap O i j ≤ window O i := inf_le_inf_left _ inf_le_left
  let r : overlap O i j ≤ window O j := inf_le_inf_left _ inf_le_right
  let t : overlap O i j ≤ O i ⊓ O j := inf_le_right
  have hh : res l (coeff O u a i) = res t (u i j ^ m) * res r (coeff O u a j) := a.property i j
  have he := congrArg (res hw) hh
  simpa only [map_mul, map_pow, res_comp] using he

private theorem chartOpenEval_overlap {m : ℕ} (a : A) (ha : a ∈ G m) (s : Grade d) (i j : ι)
    {W : X.Opens} (hi : W ≤ actualZariskiLinePowerSections_chartOpen O u (d := d) s i)
    (hj : W ≤ actualZariskiLinePowerSections_chartOpen O u (d := d) s j)
    (hw : W ≤ overlap O i j) :
    res hi (actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i a) =
      res (hw.trans (inf_le_right : overlap O i j ≤ O i ⊓ O j)) (u i j) ^ m *
        res hj (actualZariskiLineSectionRing_chartOpenEval O u (d := d) s j a) := by
  obtain ⟨b, rfl⟩ := ha
  change res hi (res (chartOpen_le O u (d := d) s i)
    (actualZariskiLineSectionRing_chart O u i (DirectSum.of Grade m b))) =
    _ * res hj (res (chartOpen_le O u (d := d) s j)
      (actualZariskiLineSectionRing_chart O u j (DirectSum.of Grade m b)))
  rw [actualZariskiLineSectionRing_chart_of, actualZariskiLineSectionRing_chart_of,
    res_comp, res_comp]
  exact chart_coefficient_overlap O u b i j hw

/-- The actual homogeneous fraction is evaluated by the original
coefficient map and the appropriate power of the inverse denominator. -/
theorem actualZariskiLineSectionProj_chartEval_mk (s : Grade d) (i : ι) (k : ℕ)
    (a : A) (ha : a ∈ G (k • d))
    (v : localFunctionRing (actualZariskiLinePowerSections_chartOpen O u (d := d) s i))
    (hv : actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i
      (denominator O u (d := d) s) * v = 1) :
    actualZariskiLineSectionProj_chartEval O u (d := d) s i
        (Away.mk G (denominator_mem O u (d := d) s) k a ha) =
      actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i a * v ^ k := by
  let f := actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i
  let z := denominator O u (d := d) s
  change Localization.awayLift f z (denominator_isUnit O u (d := d) s i)
    (Localization.mk a ⟨z ^ k, k, rfl⟩) = f a * v ^ k
  exact Localization.awayLift_mk f z a v hv k

/-- Homogeneous fractions agree on actual original chart overlaps. The
change in the numerator is the same power as the change in the denominator. -/
theorem actualZariskiLineSectionProj_chartEval_overlap (s : Grade d) (i j : ι)
    {W : X.Opens} (hi : W ≤ actualZariskiLinePowerSections_chartOpen O u (d := d) s i)
    (hj : W ≤ actualZariskiLinePowerSections_chartOpen O u (d := d) s j) :
    (res hi).comp (actualZariskiLineSectionProj_chartEval O u (d := d) s i) =
      (res hj).comp (actualZariskiLineSectionProj_chartEval O u (d := d) s j) := by
  let fi := actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i
  let fj := actualZariskiLineSectionRing_chartOpenEval O u (d := d) s j
  let z := denominator O u (d := d) s
  have hw : W ≤ overlap O i j := le_inf le_top
    (le_inf (hi.trans ((chartOpen_le O u (d := d) s i).trans inf_le_right))
      (hj.trans ((chartOpen_le O u (d := d) s j).trans inf_le_right)))
  let c := res (hw.trans (inf_le_right : overlap O i j ≤ O i ⊓ O j)) (u i j)
  obtain ⟨vi, hvi⟩ := isUnit_iff_exists_inv.mp (denominator_isUnit O u (d := d) s i)
  obtain ⟨vj, hvj⟩ := isUnit_iff_exists_inv.mp (denominator_isUnit O u (d := d) s j)
  have hzi : res hi (fi z) * res hi vi = 1 := by rw [← map_mul, hvi, map_one]
  have hzj : res hj (fj z) * res hj vj = 1 := by rw [← map_mul, hvj, map_one]
  have hz : res hi (fi z) = c ^ d * res hj (fj z) :=
    chartOpenEval_overlap O u z (denominator_mem O u (d := d) s) s i j hi hj hw
  have hV : c ^ d * res hi vi = res hj vj := by
    calc
      c ^ d * res hi vi = (res hj (fj z) * res hj vj) * (c ^ d * res hi vi) := by
        rw [hzj, one_mul]
      _ = (res hi (fi z) * res hi vi) * res hj vj := by rw [hz]; ac_rfl
      _ = res hj vj := by rw [hzi, one_mul]
  apply RingHom.ext
  intro x
  obtain ⟨k,a,ha,rfl⟩ := Away.mk_surjective G (denominator_mem O u (d := d) s) x
  simp only [RingHom.comp_apply,
    actualZariskiLineSectionProj_chartEval_mk O u (d := d) s i k a ha vi hvi,
    actualZariskiLineSectionProj_chartEval_mk O u (d := d) s j k a ha vj hvj, map_mul, map_pow]
  rw [chartOpenEval_overlap O u a ha s i j hi hj hw]
  change (c ^ (k • d) * res hj (fj a)) * res hi vi ^ k =
    res hj (fj a) * res hj vj ^ k
  rw [Nat.nsmul_eq_mul, Nat.mul_comm k d, pow_mul, ← hV, mul_pow]
  ac_rfl

/-- A structural scalar evaluated on the projective chart is its
literal restriction to the original nonvanishing open. -/
theorem actualZariskiLineSectionProj_chartEval_scalar (s : Grade d) (i : ι)
    (r : localFunctionRing (⊤ : X.Opens)) :
    actualZariskiLineSectionProj_chartEval O u (d := d) s i
        (fromZeroRingHom G (Submonoid.powers (denominator O u (d := d) s))
          (algebraMap (localFunctionRing (⊤ : X.Opens)) (G 0) r)) =
      res (show actualZariskiLinePowerSections_chartOpen O u (d := d) s i ≤ ⊤ from le_top) r := by
  let f := actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i
  let z := denominator O u (d := d) s
  change Localization.awayLift f z (denominator_isUnit O u (d := d) s i)
    (algebraMap A (Localization.Away z) (actualZariskiLineSectionRing_structureMap O u r)) = _
  rw [IsLocalization.Away.lift_eq]
  change res (chartOpen_le O u (d := d) s i)
    (actualZariskiLineSectionRing_chart O u i (actualZariskiLineSectionRing_structureMap O u r)) = _
  rw [actualZariskiLineSectionRing_chart_structureMap]
  change (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) r) =
    (X.presheaf.map (homOfLE _).op) r
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl


/-- A genuine nonvanishing original chart maps into the positive degree
projective chart by its own structure sheaf's homogeneous fractions. -/
def actualZariskiLineSectionProj_chartMap (s : Grade d) (i : ι) (hd : 0 < d) :
    (actualZariskiLinePowerSections_chartOpen O u (d := d) s i).toScheme ⟶ Proj G := by
  let U := actualZariskiLinePowerSections_chartOpen O u (d := d) s i
  refine U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (actualZariskiLineSectionProj_chartEval O u (d := d) s i)) ≫
    Proj.awayι G (denominator O u (d := d) s) (denominator_mem O u (d := d) s) hd

/-- The map to the section Proj lies over the actual original map
to the spectrum of global functions. -/
theorem actualZariskiLineSectionProj_chartMap_over (s : Grade d) (i : ι) (hd : 0 < d) :
    actualZariskiLineSectionProj_chartMap O u (d := d) s i hd ≫ gradedProjToCoefficients G =
      (actualZariskiLinePowerSections_chartOpen O u (d := d) s i).ι ≫ X.toSpecΓ := by
  let U := actualZariskiLinePowerSections_chartOpen O u (d := d) s i
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top U]
  unfold actualZariskiLineSectionProj_chartMap gradedProjToCoefficients
  simp only [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  apply congrArg (U.toSpecΓ ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact actualZariskiLineSectionProj_chartEval_scalar O u (d := d) s i r

/-- The maps from two original nonvanishing charts agree after any
literal restriction to a common open of the original scheme. -/
theorem actualZariskiLineSectionProj_chartMap_overlap (s : Grade d) (i j : ι) (hd : 0 < d)
    {W : X.Opens} (hi : W ≤ actualZariskiLinePowerSections_chartOpen O u (d := d) s i)
    (hj : W ≤ actualZariskiLinePowerSections_chartOpen O u (d := d) s j) :
    X.homOfLE hi ≫ actualZariskiLineSectionProj_chartMap O u (d := d) s i hd =
      X.homOfLE hj ≫ actualZariskiLineSectionProj_chartMap O u (d := d) s j hd := by
  unfold actualZariskiLineSectionProj_chartMap
  simp only [← Category.assoc]
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map W _ hi,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map W _ hj]
  simp only [Category.assoc, ← Spec.map_comp]
  have h := actualZariskiLineSectionProj_chartEval_overlap O u (d := d) s i j hi hj
  exact congrArg (fun f => W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) ≫
    Proj.awayι G (denominator O u (d := d) s) (denominator_mem O u (d := d) s) hd) h


end WP.AlgebraicGeometry
