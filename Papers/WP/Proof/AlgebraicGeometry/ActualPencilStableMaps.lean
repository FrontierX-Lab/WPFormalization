import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStableCover

/-! The map from the actual stable parameter family to the unmarked
table family, with ordered marks and the original pullback square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open PrestableLog PencilLift StableMarkedFamilyOver

variable {g n : ℕ} (hr : 2 < 2 * g + n) (m : ℕ)

local notation "D" => ordered m g n
local notation "M" => models hr m
local notation "W" => pointedOpen m g n
local notation "V" => locus (Pointed.prestable m g n) (pointedMap m g n) hr
local notation "P" => Pointed.proj m g n

def inclusion : (M).base ⟶ (D).base := (V).ι ≫ (W).ι

instance inclusion_open : IsOpenImmersion (inclusion hr m) :=
  IsOpenImmersion.comp _ _

abbrev baseTable := inclusion hr m ≫ (D).down

def curveTable : (M).family.prestable.curve ⟶ curve (universalParameter m g) :=
  pullback.fst (P) (V).ι ≫ Pointed.toModel m g n

theorem table_ground : (M).ground = baseTable hr m ≫ Spec.algebraMap ℂ (param m g) := by
  unfold baseTable inclusion
  simp only [Category.assoc]
  rfl

theorem table_square :
    IsPullback (curveTable hr m) (M).family.prestable.projection (family m g) (baseTable hr m) := by
  rw [show baseTable hr m = (V).ι ≫ Pointed.down m g n from Category.assoc _ _ _]
  exact (IsPullback.of_hasPullback (P) (V).ι).paste_horiz (Pointed.model_square m g n)

theorem table_marks (i : Fin n) :
    (M).family.prestable.marks i ≫ curveTable hr m = inclusion hr m ≫ (D).point i := by
  change cartesianMarks (P) (V).ι (Pointed.mark m g n) (Pointed.section_eq m g n) i ≫
    pullback.fst (P) (V).ι ≫ Pointed.toModel m g n = _
  rw [← Category.assoc, cartesianMarks_fst, Category.assoc, inclusion, Category.assoc]
  apply congrArg (fun f => (V).ι ≫ f)
  unfold Pointed.toModel Pointed.mark
  rw [← Category.assoc, actualScalarSection_snd, Category.assoc, OrderedProduct.mark_point]

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
