import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootJointLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringFirstPassage

/-! The branching law on the original finite tree projects to the original
unbiased root patch, and its increment is the same ordinary offspring law. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CutRootComparison
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

/-- The physical patch corresponding to one outgoing red-port tag. -/
def ordinaryRootTagPatch (p : OrdinaryRootTag) : PatchShape :=
  ⟨p.1, p.2.map Sum.inr⟩

private theorem ordinaryRootTagPatch_not_rootRed (p : OrdinaryRootTag) :
    ¬ RootPortRed (ordinaryRootTagPatch p) := by
  obtain ⟨s, r⟩ := p
  cases r <;> simp [ordinaryRootTagPatch, RootPortRed]

private def ordinaryRootAllowedPatchEquiv :
    OrdinaryRootTag ≃ {p : PatchShape // ¬ RootPortRed p} where
  toFun p := ⟨ordinaryRootTagPatch p, ordinaryRootTagPatch_not_rootRed p⟩
  invFun p := ⟨p.val.shape, match p.val.redLeaf with
    | some (.inr i) => some i
    | _ => none⟩
  left_inv := by
    rintro ⟨s, r⟩
    cases r <;> rfl
  right_inv := by
    rintro ⟨⟨s, r⟩, h⟩
    rcases r with _ | (⟨⟩ | j)
    · rfl
    · exact (h rfl).elim
    · rfl

/-- Forget the full black subtrees while retaining the actual original
angular root patch. -/
def ordinaryRootPatchReadout (x : OrdinaryRootForest) : RootBlobSeed :=
  ⟨ordinaryRootTagPatch x.1, x.2.1⟩

theorem measurable_ordinaryRootPatchReadout : Measurable ordinaryRootPatchReadout :=
  WP.V5.BC.measurable_sigma_sections _ fun p =>
    (WP.V5.BC.measurable_sigma_inclusion (ordinaryRootTagPatch p)).comp measurable_fst

private theorem map_ordinaryRootJointComponent_rootPatch (p : OrdinaryRootTag) :
    (ordinaryRootJointComponent p).map ordinaryRootPatchReadout =
      patchWeight (ordinaryRootTagPatch p) •
        (patchCellMeasure (ordinaryRootTagPatch p)).map (Sigma.mk (ordinaryRootTagPatch p)) := by
  let b := ordinaryRootTagPatch p
  let μ := patchWeight b • patchCellMeasure b
  let ν := Measure.pi fun _ : OrdinaryRootBlackSlot p.1 p.2 => criticalTreeMeasure (Real.pi / 2)
  let (j : OrdinaryRootBlackSlot p.1 p.2) :
      IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  have : IsProbabilityMeasure ν := inferInstance
  let includeRoot (z : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree)) :
      OrdinaryRootForest := ⟨p, z⟩
  have hσ : Measurable includeRoot :=
    WP.V5.BC.measurable_sigma_inclusion
      (B := fun z : OrdinaryRootTag => Coordinates z.1 ×
        (OrdinaryRootBlackSlot z.1 z.2 → FiniteTree)) p
  let includePatch (x : Coordinates b.shape) : RootBlobSeed := ⟨b, x⟩
  have hb : Measurable includePatch := WP.V5.BC.measurable_sigma_inclusion b
  change ((μ.prod ν).map includeRoot).map ordinaryRootPatchReadout = _
  rw [Measure.map_map measurable_ordinaryRootPatchReadout hσ]
  change (μ.prod ν).map (includePatch ∘ Prod.fst) = _
  rw [← Measure.map_map hb measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  exact Measure.map_smul _ hb.aemeasurable

private theorem cutRootMeasure_eq_rootTag_sum :
    cutRootMeasure = Measure.sum (fun p : OrdinaryRootTag =>
      patchWeight (ordinaryRootTagPatch p) •
        (patchCellMeasure (ordinaryRootTagPatch p)).map (Sigma.mk (ordinaryRootTagPatch p))) := by
  classical
  let F (p : PatchShape) : Measure RootBlobSeed :=
    patchWeight p • (patchCellMeasure p).map (Sigma.mk p)
  unfold cutRootMeasure rootPatchMeasure
  rw [Measure.restrict_sum _ measurableSet_cutRootSeedSet]
  ext U hU
  rw [Measure.sum_apply _ hU, Measure.sum_apply _ hU]
  have hAt (p : PatchShape) :
      ((F p).restrict cutRootSeedSet) U =
        if ¬ RootPortRed p then F p U else 0 := by
    rw [Measure.restrict_apply hU]
    unfold F
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion p)
        (hU.inter measurableSet_cutRootSeedSet),
      Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion p) hU]
    by_cases hp : ¬ RootPortRed p
    · rw [ite_eq_left hp]
      have hEq : Sigma.mk p ⁻¹' (U ∩ cutRootSeedSet) = Sigma.mk p ⁻¹' U := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, hp⟩⟩
      rw [hEq]
    · rw [ite_eq_right hp]
      have hEmpty : Sigma.mk p ⁻¹' (U ∩ cutRootSeedSet) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ hx => hp hx.2
      rw [hEmpty, measure_empty, mul_zero]
  change (∑' p : PatchShape, ((F p).restrict cutRootSeedSet) U) =
    ∑' p : OrdinaryRootTag, F (ordinaryRootTagPatch p) U
  simp_rw [hAt]
  have hSub :
      (∑' p : {p : PatchShape // ¬ RootPortRed p}, F p.val U) =
        ∑' p : PatchShape, if ¬ RootPortRed p then F p U else 0 := by
    let S : Set PatchShape := {p | ¬ RootPortRed p}
    let f (p : PatchShape) := F p U
    change (∑' p : S, f p) = _
    rw [tsum_subtype S f]
    apply tsum_congr
    intro p
    by_cases h : ¬ RootPortRed p <;> simp [S, f, Set.indicator, h]
  rw [← hSub]
  exact (ordinaryRootAllowedPatchEquiv.tsum_eq
    (fun x : {p : PatchShape // ¬ RootPortRed p} => F x.val U)).symm

open Classical in
/-- A shape event on the actual cut-root law is the sum of its original
angular root tag masses. -/
theorem cutRootMeasure_shapeEvent (P : PatchShape → Prop) :
    cutRootMeasure {d | P d.1} = ∑' p : OrdinaryRootTag,
      if P (ordinaryRootTagPatch p) then
        patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)
      else 0 := by
  classical
  let E : Set RootBlobSeed := {d | P d.1}
  have hE : MeasurableSet E := RedSlots.measurableSet_shapeEvent P
  rw [cutRootMeasure_eq_rootTag_sum, Measure.sum_apply _ hE]
  apply tsum_congr
  intro p
  let b := ordinaryRootTagPatch p
  let injectPatch (x : Coordinates b.shape) : RootBlobSeed := ⟨b, x⟩
  have hInclude : Measurable injectPatch := WP.V5.BC.measurable_sigma_inclusion b
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hInclude hE]
  change patchWeight b * patchCellMeasure b (injectPatch ⁻¹' E) =
    if P b then patchWeight b * patchAngularVolume b else 0
  by_cases hP : P b
  · have hPre : injectPatch ⁻¹' E = univ := by ext x; simp [injectPatch, E, hP]
    rw [hPre, ite_eq_left hP, patchAngularVolume]
  · have hPre : injectPatch ⁻¹' E = ∅ := by ext x; simp [injectPatch, E, hP]
    rw [hPre, ite_eq_right hP, measure_empty, mul_zero]

/-- The masses of original root tags grouped by their physical arity give
exactly the same offspring coefficients as the original cut-root law. -/
theorem ordinaryRootTag_mass_at_arity (k : ℕ) :
    (∑' p : OrdinaryRootTag,
      if blackPorts (ordinaryRootTagPatch p) - 1 = k then
        patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)
      else 0) = rawOffspringWeight k := by
  classical
  rw [← cutRootDegreeMeasure_succ_atom, cutRootDegreeMeasure,
    Measure.map_apply measurable_blackPortsSeed (measurableSet_singleton (k + 1)),
    cutRootMeasure_eq_rootTag_sum,
    Measure.sum_apply _ (measurable_blackPortsSeed (measurableSet_singleton (k + 1)))]
  apply tsum_congr
  intro p
  let b := ordinaryRootTagPatch p
  have hPre (U : Set ℕ) : Sigma.mk b ⁻¹'
      ((fun d : RootBlobSeed => blackPorts d.1) ⁻¹' U) =
      if blackPorts b ∈ U then univ else ∅ := by
    by_cases h : blackPorts b ∈ U <;> ext x <;> simp [h]
  have hArity : blackPorts b - 1 = k ↔ blackPorts b = k + 1 := by
    have h := blackPorts_pos b
    omega
  change (if blackPorts b - 1 = k then patchWeight b * patchAngularVolume b else 0) = _
  simp only [hArity]
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion b)
      (measurable_blackPortsSeed (measurableSet_singleton (k + 1))), hPre]
  simp only [mem_singleton_iff]
  split <;> simp [patchAngularVolume, b]

/-- The unconditioned original ordinary tree's angular root marginal is
exactly the original cut-root measure. -/
theorem ordinaryCriticalHalf_map_rootPatch :
    (criticalTreeMeasure (Real.pi / 2)).map (ordinaryRootPatchReadout ∘ ordinaryRootReadout) =
      cutRootMeasure := by
  rw [← Measure.map_map measurable_ordinaryRootPatchReadout measurable_ordinaryRootReadout,
    ordinaryCriticalHalf_map_rootReadout,
    Measure.map_sum measurable_ordinaryRootPatchReadout.aemeasurable]
  simp_rw [map_ordinaryRootJointComponent_rootPatch]
  exact cutRootMeasure_eq_rootTag_sum.symm

/-- The actual root exploration increment has the already normalized
original offspring increment distribution. -/
theorem ordinaryCriticalHalf_map_rootIncrement :
    (criticalTreeMeasure (Real.pi / 2)).map
      (fun t => (blackPorts (ordinaryRootPatchReadout (ordinaryRootReadout t)).1 : ℤ) - 2) =
      actualBCOffspringIncrement := by
  let tag := ordinaryRootPatchReadout ∘ ordinaryRootReadout
  let k (d : RootBlobSeed) := blackPorts d.1
  let f (n : ℕ) := (n : ℤ) - 2
  have hTag : Measurable tag :=
    measurable_ordinaryRootPatchReadout.comp measurable_ordinaryRootReadout
  have hk : Measurable k := measurable_blackPortsSeed
  have hf : Measurable f := measurable_of_countable _
  change (criticalTreeMeasure (Real.pi / 2)).map (f ∘ k ∘ tag) = _
  rw [← Measure.map_map hf (hk.comp hTag), ← Measure.map_map hk hTag,
    ordinaryCriticalHalf_map_rootPatch]
  rfl

/-- The original ordinary root tags index the angular shapes with a black incoming port. -/
def ordinaryRootNonRedPatchEquiv :
    OrdinaryRootTag ≃ {p : PatchShape // ¬ RootPortRed p} := ordinaryRootAllowedPatchEquiv

theorem ordinaryRootNonRedPatchEquiv_apply_val (p : OrdinaryRootTag) :
    (ordinaryRootNonRedPatchEquiv p).val = ordinaryRootTagPatch p := rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
