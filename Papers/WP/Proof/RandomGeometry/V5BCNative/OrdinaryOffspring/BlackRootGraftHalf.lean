import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftMeasure

/-! The finite native graft-angle domain has independent half-type branch
volumes, with the strict null boundary removed on each genuine branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning FixedCutProduct FirstRecordExact
open WP.V5.Brownian.BC.Geometry

private theorem strictCutCell_eq_half (θ : SpineType) (hθ : θ.val ≤ Real.pi/2) (s : Shape) :
    (WP.V5.BC.angleVolume s).restrict
      {z | StrictAdmissible θ.val s z ∧ incomingNonobtuse (decode s z)} =
    cellMeasure (Real.pi/2) s := by
  have hSet : {z | StrictAdmissible θ.val s z ∧ incomingNonobtuse (decode s z)} =
      {z | incomingNonobtuse (decode s z)} ∩ {z | StrictAdmissible θ.val s z} := by
    ext z
    exact and_comm
  have he : cellMeasure θ.val s = (WP.V5.BC.angleVolume s).restrict
      {z | StrictAdmissible θ.val s z} := Common.Followup.cellMeasure_eq_strict _ _
  rw [hSet, ← Measure.restrict_restrict (measurableSet_incoming_angle s),
    ← he, angleCell_restrict_incoming_half θ hθ]

private theorem nilStrictCell_eq_half (θ : SpineType) (s : Shape) (hs : s = .nil) :
    (WP.V5.BC.angleVolume s).restrict {z | StrictAdmissible θ.val s z} =
      cellMeasure (Real.pi/2) s := by
  subst s
  rw [Common.Followup.cellMeasure_eq_strict]
  have hs (η : SpineType) : {z : Coordinates .nil | StrictAdmissible η.val .nil z} = univ := by
    ext z
    exact iff_of_true η.property trivial
  rw [hs θ]
  exact (congrArg ((WP.V5.BC.angleVolume (.nil : Shape)).restrict) (hs halfType)).symm

/-- After cutting all actual black branches, each same-source fixed finite
shape fibre has product volume with the independently normalized half-type
angle cells. The red slot is still the actual empty coordinate only. -/
theorem ordinaryBlackGraftDomain_eq_half_product (s : Shape) (red : Option (LeafNodeIndex s))
    (shape : LeafNodeIndex s → Shape) (hRed : ∀ j, red = some j → shape j = .nil) :
    (((WP.V5.BC.angleVolume s).prod (Measure.pi fun j => WP.V5.BC.angleVolume (shape j))).restrict
      (ordinaryBlackGraftDomain s red shape)) =
      (patchCellMeasure ⟨s,red.map Sum.inr⟩).prod (Measure.pi fun j => cellMeasure (Real.pi/2) (shape j)) := by
  let A := Coordinates s
  let μ := WP.V5.BC.angleVolume s
  let ν := Measure.pi fun j => WP.V5.BC.angleVolume (shape j)
  let ν' := Measure.pi fun j => cellMeasure (Real.pi/2) (shape j)
  let p : PatchShape := ⟨s,red.map Sum.inr⟩
  let R : Set A := {x | BlobPatchCell p x}
  let D := ordinaryBlackGraftDomain s red shape
  let halfGraftChildSigmaFinite (j : LeafNodeIndex s) :
      SigmaFinite (cellMeasure (Real.pi/2) (shape j)) := by
    have he : cellMeasure (Real.pi/2) (shape j) = (WP.V5.BC.angleVolume (shape j)).restrict
        {z | StrictAdmissible (Real.pi/2) (shape j) z} :=
      Common.Followup.cellMeasure_eq_strict _ _
    rw [he]
    infer_instance
  have hR : MeasurableSet R := CyclicReroot.measurableSet_blobPatchCell p
  let C (x : A) (j : LeafNodeIndex s) : Set (Coordinates (shape j)) :=
    {z | StrictAdmissible (graftLeafIncoming halfType.val s x j) (shape j) z ∧
      (red ≠ some j → incomingNonobtuse (decode (shape j) z))}
  have hSlice (x : A) (hx : x ∈ R) : ν.restrict (univ.pi (C x)) = ν' := by
    have ht : patchIncomingType p = halfType.val := by
      have hn : ¬ RootPortRed p := by cases red <;> simp [p,RootPortRed]
      exact ite_eq_right hn
    have hxStrict : StrictAdmissible halfType.val s x := by
      change BlobPatchCell p x at hx
      rw [← ht]
      exact hx.1
    have hEach (j : LeafNodeIndex s) :
        (WP.V5.BC.angleVolume (shape j)).restrict (C x j) =
          cellMeasure (Real.pi/2) (shape j) := by
      let θ : SpineType := ⟨graftLeafIncoming halfType.val s x j,
        graftLeafIncoming_bounds_of_strict _ _ _ hxStrict j⟩
      by_cases hj : red = some j
      · have he : C x j = {z | StrictAdmissible θ.val (shape j) z} := by
          ext z
          change (_ ∧ (red ≠ some j → _)) ↔ _
          exact ⟨And.left,fun hz => ⟨hz,fun h => (h hj).elim⟩⟩
        rw [he]
        exact nilStrictCell_eq_half θ (shape j) (hRed j hj)
      · have he : C x j = {z | StrictAdmissible θ.val (shape j) z ∧ incomingNonobtuse (decode (shape j) z)} := by
          ext z
          change (StrictAdmissible θ.val (shape j) z ∧ (red ≠ some j → _)) ↔ _
          exact ⟨fun hz => ⟨hz.1,hz.2 hj⟩,fun hz => ⟨hz.1,fun _ => hz.2⟩⟩
        rw [he]
        exact strictCutCell_eq_half θ (ordinary_black_patch_graftLeafIncoming_le_half _ _ _ _ hx j hj) _
    change (Measure.pi (fun j => WP.V5.BC.angleVolume (shape j))).restrict _ = _
    rw [Measure.restrict_pi_pi]
    exact congrArg Measure.pi (funext hEach)
  have hD : MeasurableSet D := measurableSet_ordinaryBlackGraftDomain _ _ _
  change (μ.prod ν).restrict D = (μ.restrict R).prod ν'
  ext E hE
  rw [Measure.restrict_apply hE,Measure.prod_apply (hE.inter hD),Measure.prod_apply hE,
    ← lintegral_indicator hR]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ R
  · rw [indicator_of_mem hx]
    have hDslice : Prod.mk x ⁻¹' D = univ.pi (C x) := by
      ext z
      rw [Set.mem_univ_pi]
      change (BlobPatchCell p x ∧ (∀ j, StrictAdmissible (graftLeafIncoming halfType.val s x j)
        (shape j) (z j)) ∧ (∀ j, red ≠ some j → incomingNonobtuse (decode (shape j) (z j)))) ↔
        (∀ j, StrictAdmissible (graftLeafIncoming halfType.val s x j) (shape j) (z j) ∧
          (red ≠ some j → incomingNonobtuse (decode (shape j) (z j))))
      rw [eq_true (show BlobPatchCell p x from hx),true_and]
      exact forall_and.symm
    rw [preimage_inter,hDslice,← Measure.restrict_apply (hE.preimage measurable_prodMk_left),hSlice x hx]
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' D = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      exact hx hz.1
    rw [preimage_inter,he,inter_empty,measure_empty]

/-- The actual marked root and every original complete side branch have
the joint shape expansion with ordinary half-type side angle cells. -/
theorem original_black_root_and_sides_eq_half_graft_cells :
    let F : CutRecord → BlackMutantRootSeed × (List Bool → Option AngleTree) :=
      fun q => (blackMutantAtFirstCut q, blackSiblingAtFirstCut q)
    (cutRecordMeasure halfType).map F =
      Measure.sum (fun h =>
        Measure.sum (fun c : WP.V5.BC.PrefixIndex (h+1) =>
          (ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves) •
            Measure.sum (fun a : OriginalStoppedBlackGraftIndex c.val =>
              ((patchCellMeasure ⟨a.skeleton,a.red.map Sum.inr⟩).prod
                (Measure.pi fun j => cellMeasure (Real.pi/2) (a.children j))).map
                (F ∘ recordMk h ∘ prefixCellReadout h c ∘
                  (splitStoppedBlackGraft h c a.skeleton a.children a.shape_eq).symm)))) := by
  intro F
  rw [original_black_root_and_sides_eq_blackGraft_cells]
  apply congrArg Measure.sum
  funext h
  apply congrArg Measure.sum
  funext c
  congr 1
  apply congrArg Measure.sum
  funext a
  rw [ordinaryBlackGraftDomain_eq_half_product a.skeleton a.red a.children a.redNil]

end WP.V5.Brownian.BC.OrdinaryOffspring
