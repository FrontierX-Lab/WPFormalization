import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameAffineReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePowerPencilCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra

/-! Evaluation of an original degree-n section divided by the n-th power of a
pencil coordinate, over the original ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type} (p : X ⟶ Spec (CommRingCat.of K))
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "A" => actualAffineSectionRing p O u
local notation "H" => actualZariskiLineSectionRing_grade O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "W" => actualZariskiLinePowerSections_chartOpen O u

abbrev onWindow (t : L 1) (i : ι) : W t i ≤ D t := le_iSup (W t) i
abbrev frameOpen (t : L 1) (i : ι) : W t i ≤ ⊤ ⊓ O i := X.basicOpen_le (t.val i)

abbrev restrict {V U : X.Opens} (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

abbrev chart (t : L 1) (i : ι) : A →+* Γ(X, W t i) :=
  actualZariskiLineSectionRing_chartOpenEval O u t i

theorem chart_graded (t : L 1) (i : ι) {n : ℕ} (x : L n) :
    chart p O u t i (e n x) = restrict (frameOpen O u t i) (x.val i) := by
  change restrict (frameOpen O u t i)
    (actualZariskiLineSectionRing_chart O u i (DirectSum.of L n x)) = _
  rw [actualZariskiLineSectionRing_chart_of]

theorem denominator_unit (t : L 1) (i : ι) : IsUnit (chart p O u t i (e 1 t)) := by
  rw [chart_graded p O u t i t]
  exact X.toRingedSpace.isUnit_res_basicOpen (t.val i)

theorem chart_scalar (t : L 1) (i : ι) (k : K) :
    chart p O u t i (algebraMap K A k) =
      restrict (onWindow O u t i) (affineGroundConstants p (D t) k) := by
  change restrict (frameOpen O u t i) (actualZariskiLineSectionRing_chart O u i
    (actualZariskiLineSectionRing_structureMap O u (affineGroundConstantsTop p k))) = _
  have ht : affineGroundConstantsTop p = affineGroundConstants p ⊤ :=
    congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) p.appLE_eq_app.symm
  rw [actualZariskiLineSectionRing_chart_structureMap, ht]
  have h : restrict (inf_le_left : (⊤ : X.Opens) ⊓ O i ≤ ⊤)
      (affineGroundConstants p ⊤ k) = affineGroundConstants p ((⊤ : X.Opens) ⊓ O i) k :=
    ConcreteCategory.congr_hom (affineGroundConstants_restrict p inf_le_left) k
  change restrict (frameOpen O u t i) (restrict inf_le_left (affineGroundConstants p ⊤ k)) = _
  rw [h]
  exact (ConcreteCategory.congr_hom
    (affineGroundConstants_restrict p (frameOpen O u t i)) k).trans
      (ConcreteCategory.congr_hom (affineGroundConstants_restrict p (onWindow O u t i)) k).symm

private theorem mem_den (t : L 1) : e 1 t ∈ H 1 := ⟨t, rfl⟩

private theorem num_mem (n : ℕ) (a : G n) : a.val ∈ H (n • 1) := by
  rw [nsmul_eq_mul, mul_one]
  exact a.property

def fraction (t : L 1) (n : ℕ) (a : G n) : Γ(X, D t) :=
  actualZariskiLineSectionProj_globalEval O u t
    (Away.mk H (mem_den p O u t) n a.val (num_mem p O u n a))

theorem fraction_eval (t : L 1) (n : ℕ) (a : G n) (i : ι) :
    restrict (onWindow O u t i) (fraction p O u t n a) * chart p O u t i (e 1 t) ^ n =
      chart p O u t i a.val := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (denominator_unit p O u t i)
  have h := (actualZariskiLineSectionProj_globalEval_chart O u t
    (Away.mk H (mem_den p O u t) n a.val (num_mem p O u n a)) i).trans
    (actualZariskiLineSectionProj_chartEval_mk O u t i n a.val (num_mem p O u n a) v hv)
  change restrict (onWindow O u t i) (fraction p O u t n a) = chart p O u t i a.val * v ^ n at h
  rw [h, mul_assoc, ← mul_pow, mul_comm v, hv, one_pow, mul_one]

theorem onWindow_ext (t : L 1) {a b : Γ(X, D t)}
    (h : ∀ i, restrict (onWindow O u t i) a = restrict (onWindow O u t i) b) : a = b :=
  X.sheaf.eq_of_locally_eq' (W t) (D t) (fun i => homOfLE (onWindow O u t i)) le_rfl a b h

def read (t : L 1) (n : ℕ) :
    letI : Algebra K Γ(X, D t) := (affineGroundConstants p (D t)).hom.toAlgebra
    G n →ₗ[K] Γ(X, D t) := by
  letI : Algebra K Γ(X, D t) := (affineGroundConstants p (D t)).hom.toAlgebra
  refine { toFun := fraction p O u t n, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    apply onWindow_ext O u t
    intro i
    apply ((denominator_unit p O u t i).pow n).mul_right_cancel
    rw [fraction_eval, map_add, add_mul, fraction_eval, fraction_eval, Submodule.coe_add, map_add]
  · intro k x
    apply onWindow_ext O u t
    intro i
    apply ((denominator_unit p O u t i).pow n).mul_right_cancel
    rw [fraction_eval, Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul,
      chart_scalar, RingHom.id_apply, Algebra.smul_def, map_mul, mul_assoc, fraction_eval]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
