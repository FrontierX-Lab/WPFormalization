import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionSmooth
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineThreePointNormalization

/-! An irreducible three-pointed stable rational fibre is classified
on its actual scheme and with every original section. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

section ActualFibre

variable {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
  (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

local notation "X" => pullback F.prestable.projection y
local notation "p" => pullback.snd F.prestable.projection y
local notation "s" => fibreMarks F.prestable y

/-- Over every field, an irreducible actual fibre has a unique
normalization taking its actual ordered marks to 0, 1 and infinity. -/
@[instance_reducible] def actualIrreducibleTrinionFibre_markedIso_unique [IrreducibleSpace ↥X] :
    Unique (MarkedFamilyIso p (lineStructureMorphism K)
      s (specialPoint K)) := Classical.choice <| by
  let : GeometricallyReduced F.prestable.projection := F.prestable.reduced
  let : IsReduced X := GeometricallyReduced.geometrically_isReduced y _ _
    (IsPullback.of_hasPullback _ _)
  have hComponent : (Set.univ : Set ↥X) ∈ irreducibleComponents ↥X := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  obtain ⟨j,hj,hJGround,hJRange,_⟩ := F.componentStable K y _ hComponent
  let : IsClosedImmersion j := hj
  let : Surjective j := ⟨Set.range_eq_univ.mp hJRange⟩
  let : IsIso j := isIso_of_isClosedImmersion_of_surjective j
  let J := asIso j
  have hJ : J.hom ≫ p = lineStructureMorphism K := hJGround
  have hJInv : J.inv ≫ lineStructureMorphism K = p := by
    rw [← hJ, J.inv_hom_id_assoc]
  let G := cartesianPrestableFamily F.prestable y
  have hS : Function.Injective s := by
    intro i k h
    by_contra hne
    have hD := G.disjoint hne
    have hEval := congrArg (fun f : Spec (CommRingCat.of K) ⟶ X => f (groundPoint K)) h
    exact (Set.disjoint_left.mp hD) ⟨groundPoint K,rfl⟩ ⟨groundPoint K,hEval.symm⟩
  let t (i : Fin 3) := s i ≫ J.inv
  have hT (i : Fin 3) : t i ≫ lineStructureMorphism K = 𝟙 _ := by
    change (s i ≫ J.inv) ≫ lineStructureMorphism K = 𝟙 _
    rw [Category.assoc,hJInv]
    exact G.section_eq i
  obtain ⟨E,⟨hEGround,hEMarks⟩,hUnique⟩ :=
    original_projectiveLine_three_point_normalization K t hT
      (fun _ _ h => hS ((cancel_mono J.inv).mp h))
  let v : MarkedFamilyIso p (lineStructureMorphism K) s (specialPoint K) := by
    refine ⟨J.symm.trans E, ?_, ?_⟩
    · change (J.inv ≫ E.hom) ≫ _ = _
      rw [Category.assoc,hEGround,hJInv]
    · intro i
      change s i ≫ J.inv ≫ E.hom = _
      rw [← Category.assoc]
      exact hEMarks i
  refine ⟨{ default := v, uniq := ?_ }⟩
  intro w
  let E' := J.trans w.iso
  have hE' : E' = E := by
    apply hUnique
    constructor
    · change (J.hom ≫ w.iso.hom) ≫ _ = _
      rw [Category.assoc,w.hom_over,hJ]
    · intro i
      change (s i ≫ J.inv) ≫ J.hom ≫ w.iso.hom = _
      rw [Category.assoc,J.inv_hom_id_assoc,w.marks]
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change w.iso.hom = J.inv ≫ E.hom
  rw [← hE']
  exact (J.inv_hom_id_assoc w.iso.hom).symm

end ActualFibre

end WP.AlgebraicGeometry.MarkedCurves
