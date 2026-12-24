import Papers.WP.Proof.Local.GenuineCutModuli.CutFNCoordinateMeasure
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! Arrange the positive adapted FN coordinates in order: original
edge lengths, original physical twists, and the full marked child factors. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set MeasureTheory

namespace WP.V5.GenuineChildCut

open WP.External WP.V5.Local.FN WP.V5.Local.Statements

variable {n r g : ℕ} (D : MulticurveCutData n r)

abbrev CutFNPositiveChildren :=
  ∀ c : Fin D.components, PositiveFNDomain (D.genus c) (D.boundaryCount c)

/-- The actual reindexing of positive full FN coordinates into the
physical edges and each original child. -/
def cutFNPositiveCoordinates (slot : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D) :
    PositiveFNDomain g n ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D) where
  toFun p :=
    (⟨fun j => p.val.1 (slot.symm (.inl j)),fun j => p.property (slot.symm (.inl j))⟩,
      (fun j => p.val.2 (slot.symm (.inl j)),fun c =>
        ⟨(fun i => p.val.1 (slot.symm (.inr ⟨c,i⟩)),fun i => p.val.2 (slot.symm (.inr ⟨c,i⟩))),
          fun i => p.property (slot.symm (.inr ⟨c,i⟩))⟩))
  invFun p :=
    ⟨(fun i => Sum.elim p.1.val (fun j => (p.2.2 j.1).val.1 j.2) (slot i),
       fun i => Sum.elim p.2.1 (fun j => (p.2.2 j.1).val.2 j.2) (slot i)),
      fun i => by
        change 0 < Sum.elim p.1.val (fun j => (p.2.2 j.1).val.1 j.2) (slot i)
        cases slot i with
        | inl j => exact p.1.property j
        | inr j => exact (p.2.2 j.1).property j.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> dsimp only
    · cases h : slot i with
      | inl j =>
        change p.val.1 (slot.symm (.inl j)) = p.val.1 i
        rw [←h,slot.symm_apply_apply]
      | inr j =>
        change p.val.1 (slot.symm (.inr j)) = p.val.1 i
        rw [←h,slot.symm_apply_apply]
    · cases h : slot i with
      | inl j =>
        change p.val.2 (slot.symm (.inl j)) = p.val.2 i
        rw [←h,slot.symm_apply_apply]
      | inr j =>
        change p.val.2 (slot.symm (.inr j)) = p.val.2 i
        rw [←h,slot.symm_apply_apply]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change Sum.elim _ _ (slot (slot.symm (.inl i))) = p.1.val i
      simp only [Equiv.apply_symm_apply,Sum.elim_inl]
    · apply Prod.ext
      · funext i
        change Sum.elim _ _ (slot (slot.symm (.inl i))) = p.2.1 i
        simp only [Equiv.apply_symm_apply,Sum.elim_inl]
      · funext c
        apply Subtype.ext
        apply Prod.ext
        · funext i
          change Sum.elim _ _ (slot (slot.symm (.inr ⟨c,i⟩))) = (p.2.2 c).val.1 i
          simp only [Equiv.apply_symm_apply,Sum.elim_inr]
        · funext i
          change Sum.elim _ _ (slot (slot.symm (.inr ⟨c,i⟩))) = (p.2.2 c).val.2 i
          simp only [Equiv.apply_symm_apply,Sum.elim_inr]
  measurable_toFun := by
    have hVal : Measurable (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n) :=
      measurable_subtype_coe
    apply Measurable.prodMk
    · exact (measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp
        (measurable_fst.comp hVal)).subtype_mk
    · apply Measurable.prodMk
      · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp
          (measurable_snd.comp hVal)
      · apply measurable_pi_iff.mpr
        intro c
        apply Measurable.subtype_mk
        apply Measurable.prodMk
        · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp
            (measurable_fst.comp hVal)
        · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp
            (measurable_snd.comp hVal)
  measurable_invFun := by
    apply Measurable.subtype_mk
    apply Measurable.prodMk
    · apply measurable_pi_iff.mpr
      intro i
      cases slot i with
      | inl j =>
        simp only [Sum.elim_inl]
        exact (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_fst)
      | inr j =>
        simp only [Sum.elim_inr]
        exact (measurable_pi_apply j.2).comp (measurable_fst.comp
          (measurable_subtype_coe.comp ((measurable_pi_apply j.1).comp
            (measurable_snd.comp measurable_snd))))
    · apply measurable_pi_iff.mpr
      intro i
      cases slot i with
      | inl j =>
        simp only [Sum.elim_inl]
        exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
      | inr j =>
        simp only [Sum.elim_inr]
        exact (measurable_pi_apply j.2).comp (measurable_snd.comp
          (measurable_subtype_coe.comp ((measurable_pi_apply j.1).comp
            (measurable_snd.comp measurable_snd))))

/-- The subtype form of the marked coordinate product uses the physical
length measure, full real twist measure, and positive child measures. -/
theorem cutFNPositiveCoordinates_measurePreserving
    (slot : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D) :
    MeasurePreserving (cutFNPositiveCoordinates D slot) (positiveCoordinateMeasure g n)
      (positiveLengthMeasure.prod (volume.prod (Measure.pi fun c =>
        positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)))) := by
  let T := Fin r → ℝ
  let X := PositiveLengths r
  let Y := CutFNPositiveChildren D
  let Z := ∀ c : Fin D.components, FNCoordinateSpace (D.genus c) (D.boundaryCount c)
  let w : Measure T := volume
  let μ : Measure X := positiveLengthMeasure
  let ν : Measure Y := Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)
  let U : Set T := {x | ∀ i, 0 < x i}
  let E : Set Z := {z | ∀ c, z c ∈ fnPositiveCone (D.genus c) (D.boundaryCount c)}
  have hU : MeasurableSet U := by
    rw [show U = ⋂ i : Fin r, {x : T | 0 < x i} by ext x; simp [U]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hE : MeasurableSet E := by
    rw [show E = univ.pi (fun c => fnPositiveCone (D.genus c) (D.boundaryCount c)) by
      ext z
      rw [Set.mem_univ_pi]
      rfl]
    exact MeasurableSet.univ_pi fun c => (fnPositiveCone_open (D.genus c) (D.boundaryCount c)).measurableSet
  let childEmbed (z : Y) : Z := fun c => (z c).val
  have hChild : MeasurableEmbedding childEmbed :=
    (MeasurableEmbedding.subtype_coe hE).comp MeasurableEquiv.subtypePiEquivPi.symm.measurableEmbedding
  have hLength : μ.map (Subtype.val : X → T) = w.restrict U := map_comap_subtype_coe hU w
  have hMapFinite (c : Fin D.components) : SigmaFinite
      ((positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)).map Subtype.val) := by
    rw [positiveCoordinateMeasure_map]
    infer_instance
  let _ (c : Fin D.components) : SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (hMapFinite c)
  let _ : SigmaFinite μ := SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [hLength]
    infer_instance)
  let _ : SigmaFinite ν := by dsimp only [ν]; infer_instance
  have hChildMap : ν.map childEmbed = Measure.pi (fun c => fnCoordinateMeasure (D.genus c) (D.boundaryCount c)) := by
    let _ (c : Fin D.components) := hMapFinite c
    change (Measure.pi (fun c : Fin D.components => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))).map
      (fun (z : Y) c => (z c).val) = _
    rw [Measure.pi_map_pi (fun _ => measurable_subtype_coe.aemeasurable)]
    simp only [positiveCoordinateMeasure_map,fnCoordinateMeasure]
  let A : (X × T) × Y ≃ᵐ X × (T × Y) := MeasurableEquiv.prodAssoc
  let embed := Prod.map (Prod.map (Subtype.val : X → T) (id : T → T)) childEmbed
  have hg : MeasurableEmbedding embed := ((MeasurableEmbedding.subtype_coe hU).prodMap
    MeasurableEmbedding.id).prodMap hChild
  let e := embed ∘ A.symm
  have he : MeasurableEmbedding e := hg.comp A.symm.measurableEmbedding
  have hAssoc : MeasurePreserving A.symm (μ.prod (w.prod ν)) ((μ.prod w).prod ν) :=
    (measurePreserving_prodAssoc μ w ν).symm A
  have hTargetMap : (μ.prod (w.prod ν)).map e =
      ((w.restrict U).prod w).prod (Measure.pi fun c => fnCoordinateMeasure (D.genus c) (D.boundaryCount c)) := by
    rw [show e = embed ∘ A.symm from rfl,←Measure.map_map hg.measurable A.symm.measurable,hAssoc.map_eq]
    rw [show embed = Prod.map (Prod.map (Subtype.val : X → T) (id : T → T)) childEmbed from rfl,
      ←Measure.map_prod_map _ _ ((measurable_subtype_coe : Measurable (Subtype.val : X → T)).prodMap
        measurable_id) hChild.measurable,
      ←Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,hLength,hChildMap,Measure.map_id]
  let T₀ := cutFNPositiveCoordinates D slot
  have hComp : e ∘ T₀ = fun p : PositiveFNDomain g n => cutFNCoordinates D slot p.val := rfl
  refine ⟨T₀.measurable,he.map_injective ?_⟩
  change ((positiveCoordinateMeasure g n).map T₀).map e = (μ.prod (w.prod ν)).map e
  rw [Measure.map_map he.measurable T₀.measurable,hComp,hTargetMap,map_positiveCoordinateMeasure_cutFNCoordinates]

end WP.V5.GenuineChildCut
