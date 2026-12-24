import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Atlas
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeneratorBorel.Surface
import Mathlib.Logic.Encodable.Basic

/-! A fixed countable table enumerates precisely the original leaf folds
(up to repetitions and the identity). Its actual algebraic generated group
is the original holonomyGroup of ANY normalized realization. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.CodeCoordinates
open MeasureTheory Set WP.V5.Brownian.BC.Geometry Common SideDevelopment
open WP.V5.Local WP.V5.Local.Representation

def addressFold (c : Code) (p : List Bool) : PSL2 :=
  addressDevelopment c p * leafTranslation * (addressDevelopment c p)⁻¹

def generatorAt (c : Code) : Option (List Bool) → PSL2
  | none => leafTranslation
  | some p => if ValidAddress c p ∧ (trace c p).bind (fun q => nodeAngles c q.1) = none
      then addressFold c p else 1

def indexedAddress (n : ℕ) : Option (List Bool) :=
  (Encodable.decode (α := Option (List Bool)) n).getD none

def generatorTable (c : Code) (n : ℕ) : PSL2 := generatorAt c (indexedAddress n)

theorem indexedAddress_encode (a : Option (List Bool)) :
    indexedAddress (Encodable.encode a) = a := by
  simp [indexedAddress]

@[fun_prop] theorem measurable_generatorAt (a : Option (List Bool)) :
    Measurable (fun c : Code => generatorAt c a) := by
  cases a with
  | none => exact measurable_const
  | some p =>
    have hn : MeasurableSet {c : Code | (trace c p).bind (fun q => nodeAngles c q.1) = none} := by
      have hm := measurableSet_eq_fun
        (measurable_isSome.comp (measurable_trace_angles p))
        (measurable_const : Measurable (fun _ : Code => false))
      convert hm using 1
      ext c
      cases (trace c p).bind (fun q => nodeAngles c q.1) <;> simp
    exact Measurable.ite ((measurableSet_validAddress p).inter hn)
      (((measurable_addressDevelopment p).mul_const leafTranslation).mul
        (measurable_addressDevelopment p).inv) measurable_const

@[fun_prop] theorem measurable_generatorTable (n : ℕ) :
    Measurable (fun c : Code => generatorTable c n) := measurable_generatorAt (indexedAddress n)

theorem generatorAt_leaf {c : Code} (D : DevelopingAtlas c) (v : Vertex c) (hv : IsLeaf c v) :
    generatorAt c v.val = foldGenerator D v := by
  rcases v with ⟨a,h⟩
  cases a with
  | none =>
    change leafTranslation = D.chart (rootVertex c)*leafTranslation*(D.chart (rootVertex c))⁻¹
    rw [D.root_chart]
    group
  | some p =>
    have hn : (trace c p).bind (fun q => nodeAngles c q.1) = none := by
      simpa only [IsLeaf,vertexAngles,Option.bind_some] using hv
    change (if ValidAddress c p ∧ _ then _ else _) = _
    rw [ite_eq_left ⟨h,hn⟩]
    change addressDevelopment c p * leafTranslation * (addressDevelopment c p)⁻¹ =
      D.chart (addressVertex c p h)*leafTranslation*(D.chart (addressVertex c p h))⁻¹
    rw [actual_chart_eq_addressDevelopment]

theorem generatorAt_mem_holonomy {c : Code} (D : DevelopingAtlas c) (a : Option (List Bool)) :
    generatorAt c a ∈ holonomyGroup D := by
  cases a with
  | none =>
    rw [show generatorAt c none = foldGenerator D (rootVertex c) from
      generatorAt_leaf D (rootVertex c) rfl]
    exact Subgroup.subset_closure ⟨rootVertex c,rfl,rfl⟩
  | some p =>
    by_cases h : ValidAddress c p ∧ (trace c p).bind (fun q => nodeAngles c q.1) = none
    · have hv : IsLeaf c (addressVertex c p h.1) := h.2
      rw [show generatorAt c (some p) = foldGenerator D (addressVertex c p h.1) from
        generatorAt_leaf D (addressVertex c p h.1) hv]
      exact Subgroup.subset_closure ⟨addressVertex c p h.1,hv,rfl⟩
    · simp only [generatorAt,ite_eq_right h]
      exact (holonomyGroup D).one_mem

theorem actual_holonomyGroup_eq_table {c : Code} (D : DevelopingAtlas c) :
    holonomyGroup D = Subgroup.closure (Set.range (generatorTable c)) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨v,hv,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨Encodable.encode v.val,?_⟩
    rw [generatorTable,indexedAddress_encode,generatorAt_leaf D v hv]
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨n,rfl⟩
    exact generatorAt_mem_holonomy D (indexedAddress n)

theorem measurable_actualGroup_family {A : Type*} [MeasurableSpace A]
    (c : A → Code) (hc : Measurable c) (D : ∀a,DevelopingAtlas (c a))
    (H : ∀a,HolonomyRegularity (D a)) : Measurable (fun a => actualGroup (D a) (H a)) := by
  have hclosed (a : A) : IsClosed (Subgroup.closure (Set.range (generatorTable (c a))) : Set PSL2) := by
    rw [←actual_holonomyGroup_eq_table (D a)]
    exact (H a).closed
  have hstate := GeneratorBorel.measurable_tableState_family (fun a => generatorTable (c a))
    (fun n => (measurable_generatorTable n).comp hc) hclosed
  have he : (fun a => (actualGroup (D a) (H a)).val) =
      (fun a => GeneratorBorel.tableState ⟨generatorTable (c a),hclosed a⟩) := by
    funext a
    change SubgroupState.mk _ = SubgroupState.mk _
    apply congrArg SubgroupState.mk
    apply SetLike.coe_injective
    exact congrArg (fun G : Subgroup PSL2 => (G : Set PSL2)) (actual_holonomyGroup_eq_table (D a))
  exact (he.symm ▸ hstate).subtype_mk

theorem measurable_actualRealizationGroup_family {A : Type*} [MeasurableSpace A]
    (c : A → Code) (hc : Measurable c) (R : ∀a,DevelopingRealization (c a)) :
    Measurable (fun a => actualGroup (R a).atlas (R a).holonomy) :=
  measurable_actualGroup_family c hc (fun a => (R a).atlas) (fun a => (R a).holonomy)

theorem measurable_rootedHolonomyState_family {A : Type*} [MeasurableSpace A]
    (c : A → Code) (hc : Measurable c) (R : ∀a,DevelopingRealization (c a)) :
    Measurable (fun a => rootedHolonomyState (R a)) :=
  (continuous_frameConjugate rootModelFrame).measurable.comp
    (measurable_subtype_coe.comp (measurable_actualRealizationGroup_family c hc R))

set_option maxHeartbeats 1000000 in
theorem measurable_finiteGeometryGroup (F : ClassicalFiniteGeometrySource) :
    Measurable (fun t : StrictFiniteTree 0 => actualGroup
      (F.realize t).geometry.atlas (F.realize t).geometry.holonomy) :=
  measurable_actualRealizationGroup_family (fun t : StrictFiniteTree 0 => (Sum.inl t.val : Code))
    (measurable_inl.comp measurable_subtype_coe) (fun t => (F.realize t).geometry)

end WP.V5.Brownian.BC.CodeCoordinates
