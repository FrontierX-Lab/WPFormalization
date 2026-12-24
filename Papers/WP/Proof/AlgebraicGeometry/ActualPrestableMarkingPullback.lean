import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableMarkedSum
import Papers.WP.Proof.AlgebraicGeometry.IdealSheafComapProduct

/-! Arbitrary base change of the actual prestable marking and its defining ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open WP.Geometry.Prestable

variable {S T : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n) (f : T ⟶ S) (k : Fin n)

set_option maxHeartbeats 950000 in
-- The section square is identified on the literal total-space pullback.
/-- The original marked section is a Cartesian closed immersion on the
literal pullback prestable family along an arbitrary original base map. -/
theorem markedSection_baseChange_isPullback :
    IsPullback ((cartesianPrestableFamily F f).marks k) f
      (pullback.fst F.projection f) (F.marks k) := by
  let p := F.projection
  let l := pullback.fst p f
  let q := pullback.snd p f
  let σ := F.marks k
  let τ := (cartesianPrestableFamily F f).marks k
  have hτ : τ ≫ l = f ≫ σ := cartesianMarks_fst p f F.marks F.section_eq k
  have htq : τ ≫ q = 𝟙 T := (cartesianPrestableFamily F f).section_eq k
  have hσ : σ ≫ p = 𝟙 S := F.section_eq k
  refine IsPullback.of_isLimit' ⟨hτ⟩ (PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ q) ?_ ?_ ?_)
  · intro c
    have hc : c.fst ≫ q ≫ f = c.snd := by
      rw [← pullback.condition, ← Category.assoc, c.condition, Category.assoc, hσ, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, hτ, ← Category.assoc, Category.assoc c.fst q f, hc]
      exact c.condition.symm
    · rw [Category.assoc, htq, Category.comp_id]
  · intro c
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, c.condition,
      Category.assoc, hσ, Category.comp_id]
  · intro c u hu _
    rw [← hu, Category.assoc, htq, Category.comp_id]

/-- The original scheme-theoretic marking kernel is preserved on the actual
Cartesian pullback, without any flatness assumption on the base map. -/
theorem markedIdeal_baseChange :
    ((cartesianPrestableFamily F f).marks k).ker =
      (F.marks k).ker.comap (pullback.fst F.projection f) := by
  let : IsClosedImmersion (F.marks k) := prestableMarked_section_isClosedImmersion F k
  let H := markedSection_baseChange_isPullback F f k
  change ((cartesianPrestableFamily F f).marks k).ker = _
  rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
private theorem comapProductIdeal {X Y : Scheme.{0}} (f : X ⟶ Y) {J : Type}
    (s : Finset J) (I : J → Y.IdealSheafData) :
    (∏ j ∈ s, I j).comap f = ∏ j ∈ s, (I j).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Scheme.IdealSheafData.comap_top _
  | insert j t hj h => simp [Finset.prod_insert hj, idealSheafComap_mul, h]

variable {S T : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n) (f : T ⟶ S)

/-- The actual sum of the marked divisors of the Cartesian family has
the pullback defining ideal on its actual total space. -/
theorem markingDivisorIdeal_baseChange :
    markingDivisorIdeal (cartesianPrestableFamily F f) =
      (markingDivisorIdeal F).comap (pullback.fst F.projection f) := by
  unfold markingDivisorIdeal
  rw [comapProductIdeal]
  exact Finset.prod_congr rfl fun k _ => markedIdeal_baseChange F f k

private def subschemeIsoOfComap {X Y : Scheme.{0}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (J : X.IdealSheafData) (h : J = I.comap f) :
    J.subscheme ≅ pullback f I.subschemeι :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme h) ≪≫ I.comapIso f

private theorem subschemeIsoOfComap_fst {X Y : Scheme.{0}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (J : X.IdealSheafData) (h : J = I.comap f) :
    (subschemeIsoOfComap f I J h).hom ≫ pullback.fst f I.subschemeι = J.subschemeι := by
  subst J
  simp [subschemeIsoOfComap]

/-- The actual marked divisor is the literal Cartesian pullback of the
original closed marking subscheme. -/
def markingDivisor_cartesianIso :
    (markingDivisorIdeal (cartesianPrestableFamily F f)).subscheme ≅
      pullback (pullback.fst F.projection f)
        (markingDivisorIdeal F).subschemeι :=
  subschemeIsoOfComap _ _ _ (markingDivisorIdeal_baseChange F f)

/-- The Cartesian divisor identification preserves the actual divisor inclusion. -/
theorem markingDivisor_cartesianIso_fst :
    (markingDivisor_cartesianIso F f).hom ≫ pullback.fst _ _ =
      (markingDivisorIdeal (cartesianPrestableFamily F f)).subschemeι :=
  subschemeIsoOfComap_fst _ _ _ (markingDivisorIdeal_baseChange F f)

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
