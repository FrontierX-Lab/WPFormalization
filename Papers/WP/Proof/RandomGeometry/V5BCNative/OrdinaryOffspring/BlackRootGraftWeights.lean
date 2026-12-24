import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftReindex

/-! Exact scalar normalization of the original Y.3 side shapes. The
terminal hole and optional red leaf remain the original empty slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common ComponentPruning FixedCutProduct
open WP.V5.Brownian.BC.Geometry

/-- Each original finite side leaf remains both black and different from
the original distinguished continuing leaf. -/
abbrev GraftOtherBlackLeaf (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) :=
  {j : LeafNodeIndex s // red ≠ some j ∧ j ≠ mark}

local instance graftOtherBlackLeafFintype (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) : Fintype (GraftOtherBlackLeaf s red mark) := Fintype.ofFinite _

private def graftOtherBlackLeafPortEquiv (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) (hi : red ≠ some mark) :
    GraftOtherBlackLeaf s red mark ≃
      {j : BlackOffspringPort ⟨s,red.map Sum.inr⟩ // j ≠ blackPortAtLeaf s red mark hi} := by
  let f (j : GraftOtherBlackLeaf s red mark) :
      {j : BlackOffspringPort ⟨s,red.map Sum.inr⟩ // j ≠ blackPortAtLeaf s red mark hi} :=
    ⟨blackPortAtLeaf s red j.val j.property.1,fun he =>
      j.property.2 (Sum.inr.inj (congrArg (fun j : BlackOffspringPort _ => j.val.val) he))⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro j k h
    apply Subtype.ext
    exact Sum.inr.inj (congrArg
      (fun b : {b : BlackOffspringPort ⟨s,red.map Sum.inr⟩ // b ≠ blackPortAtLeaf s red mark hi} =>
        b.val.val.val) h)
  · rintro ⟨⟨⟨j,hColour⟩,hDown⟩,hMark⟩
    cases j with
    | inl j => cases j; exact (hDown rfl).elim
    | inr j =>
      have hBlack : red ≠ some j := fun he => hColour (by simp [he])
      have hSide : j ≠ mark := by
        intro he
        subst j
        exact hMark rfl
      refine ⟨⟨j,hBlack,hSide⟩,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      rfl

private theorem graftLeafPrefix_sideLeaves_eq_red_and_live (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) (hMark : red ≠ some mark) (t : LeafNodeIndex s → Shape)
    (hRed : ∀ j, red = some j → t j = .nil) :
    (graftLeafPrefix s t mark).sideLeaves =
      redBit ⟨s,red.map Sum.inr⟩ + ∑ j : GraftOtherBlackLeaf s red mark, (t j).numLeaves := by
  classical
  rw [graftLeafPrefix_sideLeaves]
  cases red with
  | none =>
    have hSum := Finset.sum_subtype (p := fun j : LeafNodeIndex s => none ≠ some j ∧ j ≠ mark)
      (F := graftOtherBlackLeafFintype s none mark) (Finset.univ.erase mark) (fun j => by simp [Finset.mem_erase]) (fun j => (t j).numLeaves)
    rw [hSum]
    simp [redBit]
  | some r =>
    have hR : r ≠ mark := fun he => hMark (congrArg some he)
    have hMem : r ∈ Finset.univ.erase mark := Finset.mem_erase.mpr ⟨hR,Finset.mem_univ _⟩
    have hSum := Finset.sum_subtype
      (p := fun j : LeafNodeIndex s => some r ≠ some j ∧ j ≠ mark)
      (F := graftOtherBlackLeafFintype s (some r) mark) ((Finset.univ.erase mark).erase r)
      (fun j => by simp [Finset.mem_erase,ne_comm])
      (fun j => (t j).numLeaves)
    rw [← Finset.sum_erase_add _ _ hMem, hSum, hRed r rfl]
    simp [redBit, Nat.add_comm]

/-- The full leaf weight of the genuine stopped source is the original
ordinary root coefficient times the normalized critical coefficients of
all original side shapes. -/
theorem ordinary_black_graft_leaf_weight (s : Shape) (red : Option (LeafNodeIndex s))
    (mark : LeafNodeIndex s) (hMark : red ≠ some mark) (t : LeafNodeIndex s → Shape)
    (hRed : ∀ j, red = some j → t j = .nil) :
    ENNReal.ofReal xiCrit ^ (graftLeafPrefix s t mark).sideLeaves =
      patchWeight ⟨s,red.map Sum.inr⟩ * ∏ j : GraftOtherBlackLeaf s red mark,
        ENNReal.ofReal xiCrit ^ (t j).numLeaves / ENNReal.ofReal ordinaryQ := by
  let p : PatchShape := ⟨s,red.map Sum.inr⟩
  let m := blackPortAtLeaf s red mark hMark
  let e : GraftOtherBlackLeaf s red mark ≃ {j : BlackOffspringPort p // j ≠ m} :=
    graftOtherBlackLeafPortEquiv s red mark hMark
  let graftOtherPortInstance : Fintype {j : BlackOffspringPort p // j ≠ m} := Fintype.ofFinite _
  have hp : ¬ RootPortRed p := by cases red <;> simp [p,RootPortRed]
  let w (j : {j : BlackOffspringPort p // j ≠ m}) := t (e.symm j).val
  have h := black_root_side_shape_weight p hp m w
  rw [← e.prod_comp (fun j => ENNReal.ofReal xiCrit ^ (w j).numLeaves / ENNReal.ofReal ordinaryQ),
    ← e.sum_comp (fun j => (w j).numLeaves)] at h
  simp only [w,Equiv.symm_apply_apply] at h
  rw [graftLeafPrefix_sideLeaves_eq_red_and_live s red mark hMark t hRed]
  exact h.symm

/-- The original normalized ordinary finite-tree probabilities sum to
one when grouped by their complete literal shapes. -/
theorem ordinary_critical_half_shape_mass_total :
    (∑' s : Shape, (ENNReal.ofReal xiCrit ^ s.numLeaves / ENNReal.ofReal ordinaryQ) *
      cellMeasure (Real.pi/2) s univ) = 1 := by
  let halfShapeProbability : IsProbabilityMeasure (criticalTreeMeasure (Real.pi/2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  have hm : criticalTreeMeasure (Real.pi/2) univ = 1 := measure_univ
  rw [← hm,criticalTreeMeasure,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) MeasurableSet.univ,Set.preimage_univ]
  change ENNReal.ofReal xiCrit ^ s.numLeaves / ENNReal.ofReal ordinaryQ * _ =
    (ENNReal.ofReal ordinaryQ)⁻¹ * (ENNReal.ofReal xiCrit ^ s.numLeaves * _)
  rw [div_eq_mul_inv]
  ac_rfl

/-- The true empty original descendant has unit angular mass. -/
theorem halfNilAngleCell_univ : cellMeasure (Real.pi/2) (.nil : Shape) univ = 1 := by
  have he : cellMeasure (Real.pi/2) (.nil : Shape) =
      (WP.V5.BC.angleVolume (.nil : Shape)).restrict
        {z | StrictAdmissible (Real.pi/2) (.nil : Shape) z} :=
    Common.Followup.cellMeasure_eq_strict _ _
  have hm : {z : Coordinates (.nil : Shape) | StrictAdmissible (Real.pi/2) (.nil : Shape) z} = univ := by
    ext z
    exact iff_of_true halfType.property trivial
  rw [he,hm,Measure.restrict_univ]
  unfold WP.V5.BC.angleVolume
  rw [Measure.pi_univ]
  simp

private theorem product_graftSideVolumes_eq_live (a : OrdinaryBlackGraftShape) :
    (∏ j, cellMeasure (Real.pi/2) (a.children j) univ) =
      ∏ j : GraftOtherBlackLeaf a.skeleton a.red a.mark, cellMeasure (Real.pi/2) (a.children j) univ := by
  classical
  let P (j : LeafNodeIndex a.skeleton) := a.red ≠ some j ∧ j ≠ a.mark
  let w (j : LeafNodeIndex a.skeleton) := cellMeasure (Real.pi/2) (a.children j) univ
  have hOff : ∏ j ∈ Finset.univ.filter (fun j => ¬P j), w j = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hP : ¬ P j := (Finset.mem_filter.mp hj).2
    have hNil : a.children j = .nil := by
      by_cases hm : j = a.mark
      · rw [hm,a.markNil]
      · exact a.redNil j (Classical.byContradiction (fun hr => hP ⟨hr,hm⟩))
    dsimp only [w]
    rw [hNil,halfNilAngleCell_univ]
  have hLive : (∏ j ∈ Finset.univ.filter P, w j) =
      ∏ j : GraftOtherBlackLeaf a.skeleton a.red a.mark, w j :=
    Finset.prod_subtype (F := graftOtherBlackLeafFintype a.skeleton a.red a.mark) (Finset.univ.filter P) (fun j => by simp [P]) w
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P w,hOff,mul_one,hLive]

/-- The marked root coefficient and the complete independent side masses
give the exact unnormalized total of each literal angular shape cell. -/
theorem ordinary_black_graft_total_side_weight (a : OrdinaryBlackGraftShape) :
    ENNReal.ofReal WP.V5.BC.criticalXi ^ (graftLeafPrefix a.skeleton a.children a.mark).sideLeaves *
      (∏ j, cellMeasure (Real.pi/2) (a.children j) univ) =
      patchWeight ⟨a.skeleton,a.red.map Sum.inr⟩ *
        ∏ j : GraftOtherBlackLeaf a.skeleton a.red a.mark,
          (ENNReal.ofReal xiCrit ^ (a.children j).numLeaves / ENNReal.ofReal ordinaryQ) *
            cellMeasure (Real.pi/2) (a.children j) univ := by
  rw [legacy_xi, ordinary_black_graft_leaf_weight a.skeleton a.red a.mark a.markBlack a.children a.redNil,
    product_graftSideVolumes_eq_live, Finset.prod_mul_distrib, mul_assoc]

end WP.V5.Brownian.BC.OrdinaryOffspring
