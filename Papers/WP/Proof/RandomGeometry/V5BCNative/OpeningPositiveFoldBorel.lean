import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldGroup
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Group

/-! The literal positive degree-one fold group varies measurably in the
old angles and the physical opening length. The table retains the actual
old fold order and replaces only its distinguished target matrix. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.CodeCoordinates WP.V5.CuspOpening

private theorem continuous_opening_pairing : Continuous (fun d : ℝ => openingMatrix d) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun d : ℝ => !![1+d,1;d,1])
  fun_prop

/-- The indexed angles-only table of actual degree-one opening
generators. Invalid addresses retain the neutral entry from the old
code table. The target entry uses the physical positive matrix. -/
def openingGeneratorAt (c : Code) (d : ℝ) (a : Option (List Bool)) : PSL2 :=
  match a with
  | none => QuotientGroup.mk (openingMatrix d)
  | some p => generatorAt c (some p)

private theorem measurable_openingGeneratorAt (a : Option (List Bool)) :
    Measurable (fun q : Code × ℝ => openingGeneratorAt q.1 q.2 a) := by
  cases a with
  | none =>
    exact ((QuotientGroup.continuous_mk.comp continuous_opening_pairing).measurable).comp measurable_snd
  | some p => exact (measurable_generatorAt (some p)).comp measurable_fst

private theorem openingGeneratorAt_leaf {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) :
    openingGeneratorAt (.inl t) d v.val.val = openingFoldGenerator D d v := by
  obtain ⟨⟨a,ha⟩,hv⟩ := v
  cases a with
  | none => simp [openingGeneratorAt,openingFoldGenerator,rootVertex]
  | some p =>
    change generatorAt (.inl t) (some p) = openingFoldGenerator D d ⟨⟨some p,ha⟩,hv⟩
    have hn : (⟨some p,ha⟩ : Vertex (.inl t)) ≠ rootVertex _ := by
      intro he
      exact Option.some_ne_none _ (congrArg Subtype.val he)
    rw [openingFoldGenerator,ite_eq_right hn]
    exact generatorAt_leaf D ⟨some p,ha⟩ hv

private theorem openingGeneratorAt_mem {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (a : Option (List Bool)) :
    openingGeneratorAt (.inl t) d a ∈ (openingFoldHom D d).range := by
  cases a with
  | none =>
    let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
    rw [show openingGeneratorAt (.inl t) d none = openingFoldGenerator D d v from
      openingGeneratorAt_leaf D d v]
    exact ⟨FreeGroup.of v,by simp [openingFoldHom]⟩
  | some p =>
    by_cases h : ValidAddress (.inl t) p ∧
        (trace (.inl t) p).bind (fun q => nodeAngles (.inl t) q.1) = none
    · let v : OpeningFoldIndex t := ⟨addressVertex (.inl t) p h.1,h.2⟩
      rw [show openingGeneratorAt (.inl t) d (some p) = openingFoldGenerator D d v from
        openingGeneratorAt_leaf D d v]
      exact ⟨FreeGroup.of v,by simp [openingFoldHom]⟩
    · simpa only [openingGeneratorAt,generatorAt,ite_eq_right h] using (openingFoldHom D d).range.one_mem

/-- The actual opened deck range is the closure of the same countable
labelled atlas table, updated at the single distinguished address. -/
theorem openingFoldGroup_eq_generator_table {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) :
    (openingFoldHom D d).range =
      Subgroup.closure (range (fun n => openingGeneratorAt (.inl t) d (indexedAddress n))) := by
  conv_lhs => rw [openingFoldHom,FreeGroup.range_lift_eq_closure]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro y ⟨v,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨Encodable.encode v.val.val,?_⟩
    change openingGeneratorAt (.inl t) d (indexedAddress (Encodable.encode v.val.val)) = _
    rw [indexedAddress_encode,openingGeneratorAt_leaf D d v]
  · apply (Subgroup.closure_le _).mpr
    rintro y ⟨n,rfl⟩
    rw [←FreeGroup.range_lift_eq_closure]
    exact openingGeneratorAt_mem D d (indexedAddress n)

/-- Arbitrarily varying actual old normalized realizations give one
jointly Borel positive deck group, using only their original codes. -/
theorem measurable_openingFoldSurfaceGroup_family {A : Type*} [MeasurableSpace A]
    (t : A → StrictFiniteTree 0) (ht : Measurable t)
    (D : ∀ a, DevelopingAtlas (.inl (t a).val)) (d : A → ℝ) (hm : Measurable d)
    (hd : ∀ a, 0 ≤ d a) :
    Measurable (fun a => openingFoldSurfaceGroup (D a) (d a) (hd a)) := by
  let code (a : A) : Code := .inl (t a).val
  have hc : Measurable code := measurable_inl.comp (measurable_subtype_coe.comp ht)
  let gen (a : A) (n : ℕ) := openingGeneratorAt (code a) (d a) (indexedAddress n)
  have hg (n : ℕ) : Measurable (fun a => gen a n) :=
    (measurable_openingGeneratorAt (indexedAddress n)).comp (hc.prodMk hm)
  have hclosed (a : A) : IsClosed (Subgroup.closure (range (gen a)) : Set PSL2) := by
    change IsClosed (Subgroup.closure (range
      (fun n => openingGeneratorAt (.inl (t a).val) (d a) (indexedAddress n))) : Set PSL2)
    rw [← openingFoldGroup_eq_generator_table (D a) (d a)]
    let := openingFoldGroup_discrete (D a) (hd a)
    exact Subgroup.isClosed_of_discreteTopology
  have hState := WP.V5.Brownian.BC.GeneratorBorel.measurable_tableState_family gen hg hclosed
  have he : (fun a => (openingFoldSurfaceGroup (D a) (d a) (hd a)).val) =
      fun a => WP.V5.Brownian.BC.GeneratorBorel.tableState ⟨gen a,hclosed a⟩ := by
    funext a
    apply congrArg SubgroupState.mk
    apply SetLike.coe_injective
    exact congrArg (fun S : Subgroup PSL2 => (S : Set PSL2))
      (openingFoldGroup_eq_generator_table (D a) (d a))
  exact (he.symm ▸ hState).subtype_mk

/-- The positive actual deck group is Borel jointly in the strict
old tree and the physical waist length used by (O.1). -/
theorem measurable_actual_opening_fold_group (F : ClassicalFiniteGeometrySource) :
    Measurable (fun p : StrictFiniteTree 0 × ℝ =>
      openingFoldSurfaceGroup (F.realize p.1).geometry.atlas
        (openingStrength p.2) (by unfold openingStrength; positivity)) := by
  apply measurable_openingFoldSurfaceGroup_family Prod.fst measurable_fst
  unfold openingStrength
  fun_prop

end WP.V5.Brownian.BC.OpeningHead
