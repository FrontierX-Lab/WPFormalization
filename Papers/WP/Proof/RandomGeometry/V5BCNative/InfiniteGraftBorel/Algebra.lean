import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteGraftBorel.Generators

/-! Exact real-leaf and identity cases of the literal full-graft table.
Artificial child incoming roots are never a geometric generator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.InfiniteGraftBorel
open MeasureTheory Set Common VertexRoot RootForestGeometry CanonicalGraftAtlas GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry WP.V5.Local StarAddressCompletion

theorem code_generator_nonleaf (c : Code) (v : Vertex c) (hn : ¬IsLeaf c v) :
    CodeCoordinates.generatorAt c v.val=1 := by
  classical
  rcases v with ⟨a,hv⟩
  cases a with
  | none => exact False.elim (hn rfl)
  | some q =>
    have hh : ¬(ValidAddress c q ∧ (trace c q).bind (fun t => nodeAngles c t.1)=none) :=
      fun h => hn h.2
    exact ite_eq_right hh

theorem realChildGeneratorAt_leaf (c : Code) (v : RealChildVertex c) (h : IsLeaf c v.val) :
    realChildGeneratorAt c v.val.val=foldGenerator (canonicalCodeAtlas c) v.val := by
  cases ha : v.val.val with
  | none => exact False.elim (v.property ha)
  | some q =>
    simpa only [realChildGeneratorAt,ha] using
      CodeCoordinates.generatorAt_leaf (canonicalCodeAtlas c) v.val h

theorem generator_left_fold (p : PatchShape) (d : Fibre p) (i : InteriorIndex p)
    (h : graftLeaf (fibreGraft p d) (Sum.inl i)) :
    generatorAt p d (Sum.inl i)=graftFoldGenerator (canonicalGraftAtlas (fibreGraft p d)) (Sum.inl i) := by
  have ha := patchVertex_address (fibreGraft p d) i
  change (patchVertex (fibreGraft p d) i).val=interiorAddress p i at ha
  simp only [generatorAt]
  erw [←ha,CodeCoordinates.generatorAt_leaf (canonicalCodeAtlas _) _ h]
  unfold foldGenerator graftFoldGenerator
  rw [canonical_chart_left]
  have hc : (canonicalCodeAtlas (VertexRoot.patchCode (fibreGraft p d))).chart
      (patchVertex (fibreGraft p d) i)=patchChart p d i := base_patch_chart_eq p d i
  erw [hc]
  group

theorem generator_right_fold (p : PatchShape) (d : Fibre p) (j : BlackPort p)
    (v : RealChildVertex ((fibreGraft p d).children j))
    (h : graftLeaf (fibreGraft p d) (Sum.inr ⟨j,v⟩)) :
    generatorAt p d (Sum.inr (j,v.val.val))=
      graftFoldGenerator (canonicalGraftAtlas (fibreGraft p d)) (Sum.inr ⟨j,v⟩) := by
  simp only [generatorAt]
  rw [realChildGeneratorAt_leaf _ v h]
  unfold foldGenerator graftFoldGenerator
  rw [canonical_chart_right]
  change childPrefix p d j *
      (CodeCoordinates.chartAt _ v.val.val*leafTranslation*(CodeCoordinates.chartAt _ v.val.val)⁻¹)*
        (childPrefix p d j)⁻¹ = _
  group

theorem generatorAt_mem_holonomy (p : PatchShape) (d : Fibre p) (a : VertexAddress p) :
    generatorAt p d a ∈ graftHolonomyGroup (canonicalGraftAtlas (fibreGraft p d)) := by
  classical
  cases a with
  | inl i =>
    by_cases h : graftLeaf (fibreGraft p d) (Sum.inl i)
    · rw [generator_left_fold p d i h]
      exact Subgroup.subset_closure ⟨Sum.inl i,h,rfl⟩
    · have ha := patchVertex_address (fibreGraft p d) i
      change (patchVertex (fibreGraft p d) i).val=interiorAddress p i at ha
      have hn : ¬IsLeaf (VertexRoot.patchCode (fibreGraft p d)) (patchVertex (fibreGraft p d) i) := h
      simp only [generatorAt]
      erw [←ha,code_generator_nonleaf _ _ hn]
      simp only [mul_one,mul_inv_cancel]
      exact (graftHolonomyGroup _).one_mem
  | inr a =>
    obtain ⟨j,a⟩ := a
    cases a with
    | none =>
      simp only [generatorAt,realChildGeneratorAt,mul_one,mul_inv_cancel]
      exact (graftHolonomyGroup _).one_mem
    | some q =>
      by_cases h : ValidAddress ((fibreGraft p d).children j) q ∧
          (trace ((fibreGraft p d).children j) q).bind
            (fun t => nodeAngles ((fibreGraft p d).children j) t.1)=none
      · let v : RealChildVertex ((fibreGraft p d).children j) :=
          ⟨addressVertex _ q h.1,by intro he;cases he⟩
        have hv : graftLeaf (fibreGraft p d) (Sum.inr ⟨j,v⟩) := h.2
        rw [show generatorAt p d (Sum.inr (j,some q))=
            graftFoldGenerator (canonicalGraftAtlas (fibreGraft p d)) (Sum.inr ⟨j,v⟩) from
              generator_right_fold p d j v hv]
        exact Subgroup.subset_closure ⟨Sum.inr ⟨j,v⟩,hv,rfl⟩
      · simp only [generatorAt,realChildGeneratorAt,CodeCoordinates.generatorAt,ite_eq_right h,
          mul_one,mul_inv_cancel]
        exact (graftHolonomyGroup _).one_mem

end WP.V5.Brownian.BC.InfiniteGraftBorel
