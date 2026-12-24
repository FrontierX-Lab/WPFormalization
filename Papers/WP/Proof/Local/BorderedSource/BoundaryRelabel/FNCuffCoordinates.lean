import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates
import Mathlib.MeasureTheory.Constructions.Pi

/-! Separate one physical cuff's length and twist in the original
positive Fenchel–Nielsen measure, leaving the common twists at the end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.V5.Local.FN WP.V5.Local.Statements

namespace WP.V5.BoundaryRelabelProposal

variable {g n : ℕ}

abbrev OtherCuffVector (i : Fin (pantsDimension g n)) := {j // j ≠ i} → ℝ

abbrev FNCuffCoordinates (i : Fin (pantsDimension g n)) :=
  ((OtherCuffVector i × ℝ) × ℝ) × OtherCuffVector i

@[instance_reducible] private def cuffFibreUnique {ι : Type*} (i : ι) : Unique {j // ¬j ≠ i} where
  default := ⟨i,not_not.mpr rfl⟩
  uniq j := Subtype.ext (not_not.mp j.property)

private def cuffVectorSplit {ι : Type*} [DecidableEq ι] (i : ι) :
    (ι → ℝ) ≃ᵐ ({j // j ≠ i} → ℝ) × ℝ :=
  letI := cuffFibreUnique i
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j ≠ i)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique _ ℝ))

private theorem cuffVectorSplit_measurePreserving {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    MeasurePreserving (cuffVectorSplit i) := by
  let := cuffFibreUnique i
  let m : Measure ℝ := volume
  let T := {j : ι // ¬j ≠ i}
  have hSplit := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => m) (fun j => j ≠ i)
  have hEval := measurePreserving_funUnique m T
  have hFinite : Subtype.fintype (fun j : ι => ¬j ≠ i) = (Unique.fintype : Fintype T) :=
    Subsingleton.elim _ _
  have hPi := congrArg (fun f : Fintype T => @Measure.pi T (fun _ => ℝ) f
    (fun _ => Real.measurableSpace) (fun _ => m)) hFinite
  rw [hPi] at hSplit
  exact ((MeasurePreserving.id (Measure.pi (fun _ : {j // j ≠ i} => m))).prod hEval).comp hSplit

/-- The selected length and twist are the two real coordinates of the
one-cuff calculation. The final factor contains all common twists. -/
def fnCuffCoordinates (i : Fin (pantsDimension g n)) :
    FNCoordinateSpace g n ≃ᵐ FNCuffCoordinates i :=
  ((cuffVectorSplit i).prodCongr (cuffVectorSplit i)).trans
    (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

theorem fnCuffCoordinates_apply (i : Fin (pantsDimension g n)) (p : FNCoordinateSpace g n) :
    fnCuffCoordinates i p = ((((fun j : {j // j ≠ i} => p.1 j.val),p.1 i),p.2 i),
      fun j : {j // j ≠ i} => p.2 j.val) := rfl

theorem fnCuffCoordinates_measurePreserving (i : Fin (pantsDimension g n)) :
    MeasurePreserving (fnCuffCoordinates i) := by
  let E := OtherCuffVector i
  have hSplit := cuffVectorSplit_measurePreserving i
  have hSwap : MeasurePreserving (MeasurableEquiv.prodComm : E × ℝ ≃ᵐ ℝ × E) volume volume :=
    Measure.measurePreserving_swap
  have hAssoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((E × ℝ) × ℝ) × E ≃ᵐ (E × ℝ) × (ℝ × E)) :=
    volume_preserving_prodAssoc
  exact (hAssoc.symm _).comp (((MeasurePreserving.id (volume : Measure (E × ℝ))).prod hSwap).comp
    (hSplit.prod hSplit))

def fnCuffPositiveSet (i : Fin (pantsDimension g n)) : Set (FNCuffCoordinates i) :=
  {p | (∀ j, 0 < p.1.1.1 j) ∧ 0 < p.1.1.2}

theorem fnCuffPositiveSet_measurable (i : Fin (pantsDimension g n)) :
    MeasurableSet (fnCuffPositiveSet i) := by
  have hProj : Measurable (fun p : FNCuffCoordinates i => p.1.1.1) := measurable_fst.fst.fst
  have h : MeasurableSet {p : FNCuffCoordinates i | ∀ j : {j // j ≠ i}, 0 < p.1.1.1 j} := by
    have hEq : {p : FNCuffCoordinates i | ∀ j : {j // j ≠ i}, 0 < p.1.1.1 j} =
        ⋂ j : {j // j ≠ i}, {p | 0 < p.1.1.1 j} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
    rw [hEq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const ((measurable_pi_apply j).comp hProj)
  exact h.inter (measurableSet_lt measurable_const measurable_fst.fst.snd)

theorem fnPositiveCone_eq_preimage_fnCuffPositiveSet (i : Fin (pantsDimension g n)) :
    fnPositiveCone g n = fnCuffCoordinates i ⁻¹' fnCuffPositiveSet i := by
  ext p
  change (∀ j, 0 < p.1 j) ↔ _
  rw [mem_preimage,fnCuffCoordinates_apply]
  change (∀ j, 0 < p.1 j) ↔ (∀ j : {j // j ≠ i}, 0 < p.1 j.val) ∧ 0 < p.1 i
  refine ⟨fun h => ⟨fun j => h j.val,h i⟩,fun h j => ?_⟩
  by_cases hj : j = i
  · exact hj ▸ h.2
  · exact h.1 ⟨j,hj⟩

/-- The positive FN measure in the actual one-cuff coordinates is
ordinary product measure restricted by the original positive lengths. -/
theorem map_positiveCoordinateMeasure_fnCuffCoordinates (i : Fin (pantsDimension g n)) :
    Measure.map (fun p : PositiveFNDomain g n => fnCuffCoordinates i p.val)
      (positiveCoordinateMeasure g n) = volume.restrict (fnCuffPositiveSet i) := by
  let e := fnCuffCoordinates i
  change Measure.map (e ∘ Subtype.val) (positiveCoordinateMeasure g n) = _
  rw [← Measure.map_map e.measurable measurable_subtype_coe,positiveCoordinateMeasure_map,
    fnPositiveCone_eq_preimage_fnCuffPositiveSet i]
  have h := Measure.restrict_map (μ := (volume : Measure (FNCoordinateSpace g n)))
    e.measurable (fnCuffPositiveSet_measurable i)
  rw [(fnCuffCoordinates_measurePreserving i).map_eq] at h
  exact h.symm

/-- The common twist coordinates retain their entire Lebesgue factor.
Only the base lengths are restricted to the positive cone. -/
theorem map_positiveCoordinateMeasure_fnCuffCoordinates_prod (i : Fin (pantsDimension g n)) :
    Measure.map (fun p : PositiveFNDomain g n => fnCuffCoordinates i p.val)
      (positiveCoordinateMeasure g n) =
        ((volume : Measure ((OtherCuffVector i × ℝ) × ℝ)).restrict
          {p | (∀ j, 0 < p.1.1 j) ∧ 0 < p.1.2}).prod volume := by
  rw [map_positiveCoordinateMeasure_fnCuffCoordinates,Measure.restrict_prod_eq_prod_univ]
  change (volume.prod volume).restrict (fnCuffPositiveSet i) = _
  congr 1
  ext p
  simp only [fnCuffPositiveSet,mem_ofPred_eq,mem_prod,mem_univ,and_true]

#print axioms map_positiveCoordinateMeasure_fnCuffCoordinates_prod
#print axioms fnCuffCoordinates_measurePreserving
#print axioms map_positiveCoordinateMeasure_fnCuffCoordinates

end WP.V5.BoundaryRelabelProposal
