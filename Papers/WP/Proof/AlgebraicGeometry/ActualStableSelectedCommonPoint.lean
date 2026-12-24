import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedChartTest

/-! Simultaneous detection of non-stability on a single geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

variable {T : Scheme.{0}} {g n m : ℕ} (i : Fin m ↪ Fin n)
    (F : StableMarkedCurveFamily T g n)

set_option maxHeartbeats 1500000 in
-- Base change of automorphisms is injective by fpqc descent for morphisms.
/-- Stability at a field extension implies stability at the original field. -/
theorem at_of_extension {K L : Type} [Field K] [Field L]
    (y : Spec (CommRingCat.of K) ⟶ T) (v : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (h : At i F (v ≫ y)) : At i F y := by
  let : Flat v := by
    obtain ⟨f, hf⟩ := Spec.map_surjective v
    rw [← hf]
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.Flat.of_isField (Field.toIsField K) f.hom)
  let : Surjective v := ⟨fun z => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ z⟩⟩
  let : QuasiCompact v := by
    obtain ⟨f, hf⟩ := Spec.map_surjective v
    rw [← hf]
    infer_instance
  let G := actualPrestableSelectedMarks i (cartesianStableFamily F y)
  let p := G.projection
  let s := G.marks
  have hs := G.section_eq
  let : Finite (MarkedFamilyIso (pullback.snd p v) (pullback.snd p v)
      (cartesianMarks p v s hs) (cartesianMarks p v s hs)) :=
    (at_pullback_iff i F y v).mpr h
  change Finite (MarkedFamilyIso p p s s)
  refine Finite.of_injective (fun a : MarkedFamilyIso p p s s => a.cartesian v hs hs) ?_
  intro a b he
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (cancel_epi (pullback.fst p v)).mp
  simpa only [MarkedFamilyIso.cartesian_hom_fst] using
    congrArg (fun u => u.iso.hom ≫ pullback.fst p v) he

/-- Every field-valued witness sits over the specified ordinary point. -/
def MissesAt (x : T) : Prop :=
  ∃ (K : Type) (_hK : Field K) (_ha : IsAlgClosed K) (y : Spec (CommRingCat.of K) ⟶ T),
    y (IsLocalRing.closedPoint K) = x ∧ ¬ At i F y

variable {α : Type} (l : α → (Fin m ↪ Fin n)) (x : T)

set_option maxHeartbeats 1800000 in
-- The residue field of the pullback point simultaneously extends both test fields.
private theorem common_of_finset (A : Finset α) (h : ∀ a ∈ A, MissesAt (l a) F x) :
    ∃ (K : Type) (_hK : Field K) (_ha : IsAlgClosed K) (y : Spec (CommRingCat.of K) ⟶ T),
      y (IsLocalRing.closedPoint K) = x ∧ ∀ a ∈ A, ¬ At (l a) F y := by
  classical
  induction A using Finset.induction with
  | empty =>
    let K := AlgebraicClosure (T.residueField x)
    let y := Spec.algebraMap (T.residueField x) K ≫ T.fromSpecResidueField x
    exact ⟨K, inferInstance, inferInstance, y, T.fromSpecResidueField_apply x _, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨K, hK, _, y, hy, hky⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨L, hL, _, z, hz, hlz⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    let : Field K := hK
    let : Field L := hL
    obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := y) (g := z)
      (IsLocalRing.closedPoint K) (IsLocalRing.closedPoint L) (hy.trans hz.symm)
    let P := pullback y z
    let M := AlgebraicClosure (P.residueField w)
    let u := Spec.algebraMap (P.residueField w) M ≫ P.fromSpecResidueField w
    let v := u ≫ pullback.fst y z
    let t := u ≫ pullback.snd y z
    have he : v ≫ y = t ≫ z := by simp only [v, t, Category.assoc, pullback.condition]
    refine ⟨M, inferInstance, inferInstance, v ≫ y, ?_, ?_⟩
    · rw [Scheme.Hom.comp_apply]
      exact (congrArg y (Subsingleton.elim _ _)).trans hy
    · intro b hb hb'
      rcases Finset.mem_insert.mp hb with rfl | hB
      · exact hky (at_of_extension _ F y v hb')
      · rw [he] at hb'
        exact hlz b hB (at_of_extension _ F z t hb')

/-- If every choice of retained indices fails somewhere over a point,
all of them fail on one and the same geometric fibre over that point. -/
theorem exists_common_miss [Finite α] (h : ∀ a, MissesAt (l a) F x) :
    ∃ (K : Type) (_hK : Field K) (_ha : IsAlgClosed K) (y : Spec (CommRingCat.of K) ⟶ T),
      y (IsLocalRing.closedPoint K) = x ∧ ∀ a, ¬ At (l a) F y := by
  let _ := Fintype.ofFinite α
  obtain ⟨K, hk, ha, y, hy, h'⟩ := common_of_finset F l x Finset.univ (fun a _ => h a)
  exact ⟨K, hk, ha, y, hy, fun a => h' a (Finset.mem_univ a)⟩

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
