import Papers.WP.Proof.Geometry.ActualSingleCuspPushIn
import Papers.WP.Proof.Geometry.ActualCoreRetraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicCusps.PushIn

section FinitePasting

variable {X ι : Type*} [TopologicalSpace X] (U T : ι → Set X)
    (E : ∀ i, X ≃ₜ ↥((T i)ᶜ))

def finiteAvoidingSet (s : Finset ι) : Set X := {x | ∀ i ∈ s, x ∉ T i}

/-- Restrict one real homeomorphism to the already deleted finite collection. -/
def insertAvoidingHomeomorph [DecidableEq ι] (s : Finset ι) (i : ι)
    (hpres : ∀ j ∈ s, ∀ x : X, (E i x).val ∉ T j ↔ x ∉ T j) :
    finiteAvoidingSet T s ≃ₜ finiteAvoidingSet T (insert i s) := by
  let h : finiteAvoidingSet T s ≃ₜ
      {z : ↥((T i)ᶜ) // ∀ j ∈ s, z.val ∉ T j} :=
    (E i).subtype (fun x => by
      constructor
      · intro hx j hj
        exact (hpres j hj x).mpr (hx j hj)
      · intro hx j hj
        exact (hpres j hj x).mp (hx j hj))
  let f : {z : ↥((T i)ᶜ) // ∀ j ∈ s, z.val ∉ T j} ≃ₜ
      finiteAvoidingSet T (insert i s) :=
    { toFun := fun x => ⟨x.val.val, by
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hj
        · exact hji.symm ▸ x.val.property
        · exact x.property j hj⟩
      invFun := fun y => ⟨⟨y.val, y.property i (Finset.mem_insert_self i s)⟩,
        fun j hj => y.property j (Finset.mem_insert_of_mem hj)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x j hj => by
          rcases Finset.mem_insert.mp hj with hji | hj
          · exact hji.symm ▸ x.val.property
          · exact x.property j hj)
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk
          (fun (y : finiteAvoidingSet T (insert i s)) =>
            y.property i (Finset.mem_insert_self i s))).subtype_mk
            (fun (y : finiteAvoidingSet T (insert i s)) j hj =>
              y.property j (Finset.mem_insert_of_mem hj)) }
  exact h.trans f

theorem disjointPush_preserves_other
    (hTU : ∀ i, T i ⊆ U i)
    (hdisj : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))))
    (hfix : ∀ i x, x ∉ U i → (E i x).val = x)
    (hsupp : ∀ i x, x ∈ closure (U i) → (E i x).val ∈ closure (U i))
    (i j : ι) (hij : i ≠ j) (x : X) : (E i x).val ∉ T j ↔ x ∉ T j := by
  by_cases hx : x ∈ closure (U i)
  · have hy := hsupp i x hx
    have hxn : x ∉ T j := fun ht =>
      disjoint_left.mp (hdisj hij) hx (subset_closure (hTU j ht))
    have hyn : (E i x).val ∉ T j := fun ht =>
      disjoint_left.mp (hdisj hij) hy (subset_closure (hTU j ht))
    exact iff_of_true hyn hxn
  · rw [hfix i x (fun hu => hx (subset_closure hu))]

theorem exists_finiteDisjointPush
    (hTU : ∀ i, T i ⊆ U i)
    (hdisj : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))))
    (hfix : ∀ i x, x ∉ U i → (E i x).val = x)
    (hsupp : ∀ i x, x ∈ closure (U i) → (E i x).val ∈ closure (U i))
    (s : Finset ι) :
    ∃ e : X ≃ₜ finiteAvoidingSet T s,
      (∀ x, (∀ i ∈ s, x ∉ U i) → (e x).val = x) ∧
      (∀ i ∈ s, ∀ x ∈ closure (U i), (e x).val = (E i x).val) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he : finiteAvoidingSet T ∅ = univ := by ext x; simp [finiteAvoidingSet]
      refine ⟨(Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr he.symm), ?_, ?_⟩
      · intro x _
        rfl
      · intro i hi
        exact False.elim (Finset.notMem_empty i hi)
  | @insert i s hi ih =>
      obtain ⟨e, hfixed, hlocal⟩ := ih
      have hp : ∀ j ∈ s, ∀ x : X, (E i x).val ∉ T j ↔ x ∉ T j := by
        intro j hj x
        exact disjointPush_preserves_other U T E hTU hdisj hfix hsupp i j
          (fun hij : i = j => hi (hij.symm ▸ hj)) x
      refine ⟨e.trans (insertAvoidingHomeomorph T E s i hp), ?_, ?_⟩
      · intro x hx
        change (E i (e x).val).val = x
        rw [hfixed x (fun j hj => hx j (Finset.mem_insert_of_mem hj))]
        exact hfix i x (hx i (Finset.mem_insert_self i s))
      · intro j hj x hx
        change (E i (e x).val).val = (E j x).val
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          have hxfix : ∀ j ∈ s, x ∉ U j := by
            intro j hj hu
            exact disjoint_left.mp (hdisj (fun hij : i = j => hi (hij.symm ▸ hj))) hx
              (subset_closure hu)
          rw [hfixed x hxfix]
        · have hij : i ≠ j := fun hij : i = j => hi (hij.symm ▸ hj)
          rw [hlocal j hj x hx]
          exact hfix i _ (fun hu =>
            disjoint_left.mp (hdisj hij) (subset_closure hu) (hsupp j x hx))

end FinitePasting

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)

local instance cuspClassDecidableEq : DecidableEq (ParabolicCuspClass Γ) :=
  Classical.typeDecidableEq _

def outerCuspDepth (δ : ℝ) : ℝ := (δ + 1 / 4) / 2

include hsmall in
theorem lt_outerCuspDepth : δ < outerCuspDepth δ := by
  dsimp [outerCuspDepth]
  linarith

include hsmall in
theorem outerCuspDepth_lt_quarter : outerCuspDepth δ < 1 / 4 := by
  dsimp [outerCuspDepth]
  linarith

def classCuspPushIn (c : ParabolicCuspClass Γ) :
    OrbitSurface Γ ≃ₜ ↥((closure (cuspClassRegionAt Γ δ c))ᶜ) := by
  let e := singleCuspPushInHomeomorph Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) δ (outerCuspDepth δ) hδ
    (lt_outerCuspDepth δ hsmall) (outerCuspDepth_lt_quarter δ hsmall)
  exact e.trans (Homeomorph.setCongr
    (congrArg (fun s : Set (OrbitSurface Γ) => (closure s)ᶜ)
      (cuspClassRegionAt_representative Γ δ c).symm))

include hδ hsmall in
theorem classCuspPushIn_fixed (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ)
    (hx : x ∉ cuspClassRegionAt Γ (outerCuspDepth δ) c) :
    (classCuspPushIn Γ δ hδ hsmall c x).val = x := by
  rw [cuspClassRegionAt_representative] at hx
  exact singleCuspPushInHomeomorph_fixed Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) δ (outerCuspDepth δ) hδ
    (lt_outerCuspDepth δ hsmall) (outerCuspDepth_lt_quarter δ hsmall) x hx

include hδ hsmall in
theorem classCuspPushIn_mem_closure_iff (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ) :
    (classCuspPushIn Γ δ hδ hsmall c x).val ∈
        closure (cuspClassRegionAt Γ (outerCuspDepth δ) c) ↔
      x ∈ closure (cuspClassRegionAt Γ (outerCuspDepth δ) c) := by
  rw [cuspClassRegionAt_representative Γ (outerCuspDepth δ) c]
  exact singleCuspPushInHomeomorph_mem_closure_iff Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) δ (outerCuspDepth δ) hδ
    (lt_outerCuspDepth δ hsmall) (outerCuspDepth_lt_quarter δ hsmall) x

include hδ hsmall in
theorem classInnerTail_subset_outer (c : ParabolicCuspClass Γ) :
    closure (cuspClassRegionAt Γ δ c) ⊆ cuspClassRegionAt Γ (outerCuspDepth δ) c := by
  rw [cuspClassRegionAt_representative Γ δ c,
    cuspClassRegionAt_representative Γ (outerCuspDepth δ) c]
  exact innerClosedTail_subset_outer Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) δ (outerCuspDepth δ) hδ
    (lt_outerCuspDepth δ hsmall) (outerCuspDepth_lt_quarter δ hsmall)

include hf hδ hsmall in
theorem exists_actualFiniteCuspPush :
    ∃ e : OrbitSurface Γ ≃ₜ finiteAvoidingSet
        (fun c : ParabolicCuspClass Γ => closure (cuspClassRegionAt Γ δ c))
        (actualCuspEnumeration Γ hf).toFinset,
      (∀ x, (∀ c, x ∉ cuspClassRegionAt Γ (outerCuspDepth δ) c) → (e x).val = x) ∧
      (∀ c, ∀ x ∈ closure (cuspClassRegionAt Γ (outerCuspDepth δ) c),
        (e x).val = (classCuspPushIn Γ δ hδ hsmall c x).val) := by
  classical
  have ho : 0 < outerCuspDepth δ := hδ.trans (lt_outerCuspDepth δ hsmall)
  obtain ⟨e, he, hl⟩ := exists_finiteDisjointPush
    (fun c => cuspClassRegionAt Γ (outerCuspDepth δ) c)
    (fun c => closure (cuspClassRegionAt Γ δ c)) (classCuspPushIn Γ δ hδ hsmall)
    (classInnerTail_subset_outer Γ δ hδ hsmall)
    (cuspClassClosedTails_pairwiseDisjoint Γ (outerCuspDepth δ) ho
      (outerCuspDepth_lt_quarter δ hsmall))
    (classCuspPushIn_fixed Γ δ hδ hsmall)
    (fun c x hx => (classCuspPushIn_mem_closure_iff Γ δ hδ hsmall c x).mpr hx)
    (actualCuspEnumeration Γ hf).toFinset
  refine ⟨e, fun x hx => he x (fun c _ => hx c), ?_⟩
  intro c x hx
  exact hl c (by simpa only [List.mem_toFinset] using mem_actualCuspEnumeration Γ hf c) x hx

include hf in
theorem finiteAvoidingSet_eq_coreInterior :
    finiteAvoidingSet (fun c : ParabolicCuspClass Γ => closure (cuspClassRegionAt Γ δ c))
      (actualCuspEnumeration Γ hf).toFinset = interior (deepParabolicTruncation Γ δ) := by
  classical
  let := finite_parabolicCuspClass Γ hf
  rw [deepParabolicTruncation, interior_compl, parabolicThinPart_eq_cuspClassRegions,
    closure_iUnion_of_finite]
  ext x
  simp only [finiteAvoidingSet, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h c
    exact h c (by simpa only [List.mem_toFinset] using mem_actualCuspEnumeration Γ hf c)
  · intro h c _
    exact h c

/-- The original complete finite-area quotient is homeomorphic to the true entire
ambient interior of its same depth core, with every finite cusp datum constructed internally. -/
def actualCoreInteriorHomeomorph :
    OrbitSurface Γ ≃ₜ interior (deepParabolicTruncation Γ δ) :=
  (exists_actualFiniteCuspPush Γ hf δ hδ hsmall).choose.trans
    (Homeomorph.setCongr (finiteAvoidingSet_eq_coreInterior Γ hf δ))

theorem actualCoreInteriorHomeomorph_fixed (x : OrbitSurface Γ)
    (hx : x ∉ parabolicThinPart Γ (outerCuspDepth δ)) :
    (actualCoreInteriorHomeomorph Γ hf δ hδ hsmall x).val = x := by
  apply (exists_actualFiniteCuspPush Γ hf δ hδ hsmall).choose_spec.1 x
  intro c hc
  apply hx
  rw [parabolicThinPart_eq_cuspClassRegions]
  exact mem_iUnion.mpr ⟨c, hc⟩

theorem actualCoreInteriorHomeomorph_local (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ)
    (hx : x ∈ closure (cuspClassRegionAt Γ (outerCuspDepth δ) c)) :
    (actualCoreInteriorHomeomorph Γ hf δ hδ hsmall x).val =
      (classCuspPushIn Γ δ hδ hsmall c x).val :=
  (exists_actualFiniteCuspPush Γ hf δ hδ hsmall).choose_spec.2 c x hx

end WP.Geometry.HyperbolicCusps.PushIn
