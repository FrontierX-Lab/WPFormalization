import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.FreeIff
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.LocalData
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPLeafFrame

/-! Re-rooting the original old WP tree advances its physical cusp
without changing the ideal-triangle gluing centers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.VertexRoot WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.FiniteAnySidePriorProposal WP.V5.Brownian.BC.FiniteForestGeometry
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Brownian.BC.SideDevelopment

private def oldCuspRotation (t : FiniteTree) (v : Vertex (.inl t)) : Fin 3 :=
  if vertexOnReversedPath t.1 ((vertexIndexEquiv t).symm v) then 1 else 0

private theorem old_cusp_rotation_port (t : FiniteTree) (v : Vertex (.inl t)) (j : Fin 3) :
    turnSide (oldCuspRotation t v) j =
      successorPortEquiv t.1 ((vertexIndexEquiv t).symm v) j := by
  unfold oldCuspRotation successorPortEquiv
  split <;> rfl

private theorem old_wp_cycle_lambda_ratio (t : FiniteTree)
    (ht : StrictAdmissible 0 t.1 t.2) (v : Vertex (.inl t)) :
    ∃ a : ℝ, 0<a ∧ ∀ j,
      vertexLambdas (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v)
        (successorPortEquiv t.1 ((vertexIndexEquiv t).symm v) j) =
        a*vertexLambdas (.inl t) v j := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv t.1).surjective i
  simp only [(vertexIndexEquiv t).symm_apply_apply]
  rcases i with i | i
  · let v := actualCubicVertex t i
    let v' := actualCubicVertex (successorFiniteTree t) (successorCubicEquiv t.1 i)
    let A := incomingLambda (.inl t) v
    let A' := incomingLambda (.inl (successorFiniteTree t)) v'
    let ab := cubicAngles t.1 t.2 i
    have hA : 0 < A := Real.exp_pos _
    have hA' : 0 < A' := Real.exp_pos _
    have hOld : vertexAngles (.inl t) v = some ab := actual_vertexAngles_cubic t i
    have hNew :
        vertexAngles (.inl (successorFiniteTree t)) v' =
          some (if leftSpineCubic t.1 i then rotateAngles ab else ab) := by
      exact (actual_vertexAngles_cubic (successorFiniteTree t) (successorCubicEquiv t.1 i)).trans
        (congrArg some (successor_cubicAngles t.1 t.2 i))
    change ∃ a : ℝ, 0<a ∧ ∀ j,
      vertexLambdas (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v)
        (successorPortEquiv t.1 (vertexPartitionEquiv t.1 (Sum.inl i)) j) =
        a*vertexLambdas (.inl t) v j
    rw [successorGeometricVertex_cubic, successorPort_cubic]
    cases hPath : leftSpineCubic t.1 i
    · simp only [hPath,Bool.false_eq_true,↓reduceIte] at hNew ⊢
      refine ⟨A'/A,div_pos hA' hA,fun j => ?_⟩
      rw [actual_vertexLambdas_head _ v' ab hNew,actual_vertexLambdas_head _ v ab hOld]
      change A' * headLambdas ab j = A'/A*(A*headLambdas ab j)
      field_simp
    · simp only [hPath,↓reduceIte] at hNew ⊢
      have hAb := strict_cubicAngles_positive t.1 0 t.2 ht i
      have hQ : 0 < headLambdas ab 1 := by
        have hLength := vertexLambdas_positive (.inl t) ht v 1
        rw [actual_vertexLambdas_head _ v ab hOld] at hLength
        exact pos_of_mul_pos_right hLength hA.le
      refine ⟨A'/A/headLambdas ab 1,div_pos (div_pos hA' hA) hQ,fun j => ?_⟩
      rw [actual_vertexLambdas_head _ v' (rotateAngles ab) hNew,
        actual_vertexLambdas_head _ v ab hOld,rotateAngles_lambda_cycle _ hAb]
      have hj : ((finRotate 3).symm j)+1 = j := by
        simpa only [finRotate_apply] using (finRotate 3).apply_symm_apply j
      rw [hj]
      change A'*(headLambdas ab j/headLambdas ab 1) =
        A'/A/headLambdas ab 1 * (A*headLambdas ab j)
      field_simp
  · let v := actualLeafVertex t i
    let v' := actualLeafVertex (successorFiniteTree t) (successorLeafEquiv t.1 i)
    let A := incomingLambda (.inl t) v
    let A' := incomingLambda (.inl (successorFiniteTree t)) v'
    have hA : 0 < A := Real.exp_pos _
    have hA' : 0 < A' := Real.exp_pos _
    change ∃ a : ℝ, 0<a ∧ ∀ j,
      vertexLambdas (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v)
        (successorPortEquiv t.1 (vertexPartitionEquiv t.1 (Sum.inr i)) j) =
        a*vertexLambdas (.inl t) v j
    rw [successorGeometricVertex_leaf]
    refine ⟨A'/A,div_pos hA' hA,fun j => ?_⟩
    have hV : vertexAngles (.inl t) v = none := actual_vertexAngles_leaf t i
    have hV' : vertexAngles (.inl (successorFiniteTree t)) v' = none :=
      actual_vertexAngles_leaf (successorFiniteTree t) (successorLeafEquiv t.1 i)
    change vertexLambdas (.inl (successorFiniteTree t)) v' _ =
      A'/A*vertexLambdas (.inl t) v j
    simp only [vertexLambdas,hV,hV']
    change A' = A'/A*A
    field_simp

/-- The explicit next-cusp recoding preserves both physical side
coordinates of every original sewn seam. The apparent local change of
lambda scales cancels out of the normalized center formula. -/
theorem old_wp_cycle_vertex_centres (t : FiniteTree)
    (ht : StrictAdmissible 0 t.1 t.2) (v : Vertex (.inl t)) (j : Fin 3) :
    vertexCentre (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v)
      (successorPortEquiv t.1 ((vertexIndexEquiv t).symm v) j) =
      vertexCentre (.inl t) v j := by
  let t' := successorFiniteTree t
  let v' := successorGeometricVertexEquiv t v
  let r := oldCuspRotation t v
  have ht' : StrictAdmissible 0 t'.1 t'.2 := (successorCoordinates_free_iff t.1 t.2).mpr ht
  obtain ⟨a,ha,hLength⟩ := old_wp_cycle_lambda_ratio t ht v
  have hLength' (k : Fin 3) : vertexLambdas (.inl t') v' (turnSide r k) =
      a*vertexLambdas (.inl t) v k := by
    rw [old_cusp_rotation_port]
    exact hLength k
  have hn (k : Fin 3) : vertexLambdas (.inl t) v k ≠ 0 :=
    (vertexLambdas_positive (.inl t) ht v k).ne'
  have hn' (k : Fin 3) : vertexLambdas (.inl t') v' k ≠ 0 :=
    (vertexLambdas_positive (.inl t') ht' v' k).ne'
  rw [←old_cusp_rotation_port,vertexCentre_logRatio _ _ hn',vertexCentre_logRatio _ _ hn,
    ←turnSide_add,←turnSide_add,hLength',hLength',Real.log_mul ha.ne' (hn (j+1)),
    Real.log_mul ha.ne' (hn (j+2))]
  ring

/-- The cyclic boundary successor preserves the actual folded leaves. -/
theorem old_wp_cycle_isLeaf_iff (t : FiniteTree) (v : Vertex (.inl t)) :
    IsLeaf (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v) ↔
      IsLeaf (.inl t) v := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv t.1).surjective i
  rcases i with i|i
  · change IsLeaf _ (successorGeometricVertexEquiv t (actualCubicVertex t i)) ↔
      IsLeaf _ (actualCubicVertex t i)
    rw [successorGeometricVertex_cubic]
    have hv := actual_vertexAngles_cubic t i
    have hv' := actual_vertexAngles_cubic (successorFiniteTree t) (successorCubicEquiv t.1 i)
    change vertexAngles (.inl (successorFiniteTree t)) _ = none ↔ vertexAngles (.inl t) _ = none
    rw [show vertexAngles (.inl t) (actualCubicVertex t i) = _ from hv,
        show vertexAngles (.inl (successorFiniteTree t))
          (actualCubicVertex (successorFiniteTree t) (successorCubicEquiv t.1 i)) = _ from hv']
    simp only [Option.some_ne_none]
  · change IsLeaf _ (successorGeometricVertexEquiv t (actualLeafVertex t i)) ↔
      IsLeaf _ (actualLeafVertex t i)
    rw [successorGeometricVertex_leaf]
    have hv := actual_vertexAngles_leaf t i
    have hv' := actual_vertexAngles_leaf (successorFiniteTree t) (successorLeafEquiv t.1 i)
    have hOld : IsLeaf (.inl t) (actualLeafVertex t i) := hv
    have hNew : IsLeaf (.inl (successorFiniteTree t))
      (actualLeafVertex (successorFiniteTree t) (successorLeafEquiv t.1 i)) := hv'
    exact ⟨fun _ => hOld,fun _ => hNew⟩

private theorem old_cusp_rotation_leaf (t : FiniteTree) (v : Vertex (.inl t))
    (hv : IsLeaf (.inl t) v) : oldCuspRotation t v = 0 := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv t.1).surjective i
  rcases i with i|i
  · simp only [IsLeaf,actual_vertexAngles_cubic,Option.some_ne_none] at hv
  · simp only [oldCuspRotation,(vertexIndexEquiv t).symm_apply_apply,vertexOnReversedPath,
      (vertexPartitionEquiv t.1).symm_apply_apply,Sum.elim_inr,Bool.false_eq_true,↓reduceIte]

private theorem old_cusp_rotation_smul (t : FiniteTree) (v : Vertex (.inl t)) (j : Fin 3) (s : ℝ) :
    ((QuotientGroup.mk triangleCycleMatrix : PSL2) ^ (oldCuspRotation t v).val) • sidePoint j s =
      sidePoint (successorPortEquiv t.1 ((vertexIndexEquiv t).symm v) j) s := by
  rw [←old_cusp_rotation_port]
  unfold oldCuspRotation
  split
  · rw [show (1:Fin 3).val = 1 from rfl,pow_one]
    change planeTriangleCycle (sidePoint j s) = sidePoint ((finRotate 3).symm j) s
    exact congrArg Subtype.val (triangleCycle_triangleSide j s)
  · simp [turnSide]

private theorem old_cusp_atlas_paired_match {c : Code} (D : DevelopingAtlas c)
    {v w : Vertex c} {j k : Fin 3} (h : Paired c v j w k) (s : ℝ) :
    D.chart v • sidePoint j s = D.chart w • sidePoint k (vertexCentre c v j + vertexCentre c w k - s) := by
  rcases h with h|h
  · exact D.edge_match _ _ _ _ _ h
  have he := D.edge_match w v k j (vertexCentre c v j + vertexCentre c w k - s) h
  rw [show vertexCentre c w k + vertexCentre c v j -
    (vertexCentre c v j + vertexCentre c w k - s) = s by ring] at he
  exact he.symm

/-- Advancing the root cusp of the same finite tree gives one actual
hyperbolic frame change on the two entire developed quotients. Every leaf
period is conjugate by that same frame after the explicit leaf rotation. -/
theorem old_wp_cycle_holonomy_with_leaf_charts (t : FiniteTree) (ht : StrictAdmissible 0 t.1 t.2)
    (D : DevelopingAtlas (.inl t)) (E : DevelopingAtlas (.inl (successorFiniteTree t))) :
    ∃ C : PSL2,
      (holonomyGroup D).map (MulAut.conj C).toMonoidHom = holonomyGroup E ∧
      ∀ v : Vertex (.inl t), IsLeaf (.inl t) v →
        C * foldGenerator D v * C⁻¹ = foldGenerator E (successorGeometricVertexEquiv t v) ∧
        C * D.chart v = E.chart (successorGeometricVertexEquiv t v) := by
  let t' := successorFiniteTree t
  let e := successorGeometricVertexEquiv t
  let P (v : Vertex (.inl t)) := successorPortEquiv t.1 ((vertexIndexEquiv t).symm v)
  let R (v : Vertex (.inl t)) : PSL2 :=
    (QuotientGroup.mk triangleCycleMatrix : PSL2) ^ (oldCuspRotation t v).val
  let Q (v : Vertex (.inl t)) := E.chart (e v) * R v * (D.chart v)⁻¹
  have hRead (v : Vertex (.inl t)) (j : Fin 3) (s : ℝ) :
      Q v • (D.chart v • sidePoint j s) = E.chart (e v) • sidePoint (P v j) s := by
    dsimp only [Q]
    rw [mul_smul,inv_smul_smul,mul_smul]
    exact congrArg (fun z : ℍ => E.chart (e v) • z) (old_cusp_rotation_smul t v j s)
  have hLocal (v w : Vertex (.inl t)) (j k : Fin 3) (h : Paired (.inl t) v j w k) :
      Q v = Q w := by
    have hNew : Paired (.inl t') (e v) (P v j) (e w) (P w k) :=
      (actual_successor_Paired t v j w k).mpr h
    have hBoth (s : ℝ) : Q v • (D.chart v • sidePoint j s) =
        Q w • (D.chart v • sidePoint j s) := by
      rw [hRead,old_cusp_atlas_paired_match E hNew,
        old_wp_cycle_vertex_centres t ht v j,old_wp_cycle_vertex_centres t ht w k,
        ←hRead,←old_cusp_atlas_paired_match D h]
    apply psl_eq_of_agree_two _ _ (D.chart v • sidePoint j 0) (D.chart v • sidePoint j 1)
      (fun he => zero_ne_one (sidePoint_injective j ((MulAction.injective (D.chart v)) he)))
      (hBoth 0) (hBoth 1)
  let C := Q (rootVertex (.inl t))
  have hAddresses (p : List Bool) (hp : ValidAddress (.inl t) p) :
      Q (addressVertex (.inl t) p hp) = C := by
    induction p using List.reverseRecOn with
    | nil =>
      have he : AdjacentSides (.inl t) (rootVertex (.inl t)) 0 (addressVertex (.inl t) [] hp) 0 :=
        ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
      exact (hLocal _ _ _ _ (Or.inl he)).symm
    | append_singleton p b ih =>
      have hParent := validAddress_of_snoc hp
      have he : AdjacentSides (.inl t) (addressVertex (.inl t) p hParent) (childSide b)
          (addressVertex (.inl t) (p++[b]) hp) 0 :=
        ⟨rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩
      exact (hLocal _ _ _ _ (Or.inl he)).symm.trans (ih hParent)
  have hGlobal (v : Vertex (.inl t)) : Q v = C := by
    obtain ⟨p,hp⟩ := v
    cases p with
    | none => rfl
    | some p => exact hAddresses p hp
  have hFold (v : Vertex (.inl t)) (hv : IsLeaf (.inl t) v) :
      C * foldGenerator D v * C⁻¹ = foldGenerator E (e v) := by
    rw [←hGlobal v]
    simp only [Q,R,old_cusp_rotation_leaf t v hv,Fin.val_zero,pow_zero,mul_one,foldGenerator]
    group
  have hChart (v : Vertex (.inl t)) (hv : IsLeaf (.inl t) v) :
      C * D.chart v = E.chart (e v) := by
    rw [←hGlobal v]
    simp only [Q,R,old_cusp_rotation_leaf t v hv,Fin.val_zero,pow_zero,mul_one,inv_mul_cancel_right]
  refine ⟨C,?_,fun v hv => ⟨hFold v hv,hChart v hv⟩⟩
  rw [holonomyGroup,MonoidHom.map_closure,holonomyGroup]
  congr 1
  ext g
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨e v,(old_wp_cycle_isLeaf_iff t v).mpr hv,hFold v hv⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨v,rfl⟩ := e.surjective v
    have hv' := (old_wp_cycle_isLeaf_iff t v).mp hv
    exact ⟨foldGenerator D v,⟨v,hv',rfl⟩,hFold v hv'⟩

/-- The same cyclic frame change conjugates each original folded leaf
generator and hence the whole native holonomy group. -/
theorem old_wp_cycle_holonomy (t : FiniteTree) (ht : StrictAdmissible 0 t.1 t.2)
    (D : DevelopingAtlas (.inl t)) (E : DevelopingAtlas (.inl (successorFiniteTree t))) :
    ∃ C : PSL2,
      (holonomyGroup D).map (MulAut.conj C).toMonoidHom = holonomyGroup E ∧
      ∀ v : Vertex (.inl t), IsLeaf (.inl t) v →
        C * foldGenerator D v * C⁻¹ = foldGenerator E (successorGeometricVertexEquiv t v) := by
  obtain ⟨C,hGroup,hLeaf⟩ := old_wp_cycle_holonomy_with_leaf_charts t ht D E
  exact ⟨C,hGroup,fun v hv => (hLeaf v hv).1⟩

open WP.V5.Local.Representation

/-- The actual folded cusp of this leaf in the same coherent lift used
by the finite geometric realization. -/
def oldTreeCuspDeck {t : FiniteTree} (D : FiniteRealization t)
    (v : Vertex (.inl t)) (hv : IsLeaf (.inl t) v) : D.cusps.lift.group :=
  D.cusps.lift.equivalence.symm
    ⟨foldGenerator D.geometry.atlas v,Subgroup.subset_closure ⟨v,hv,rfl⟩⟩

private theorem old_tree_cusp_deck_projects {t : FiniteTree} (D : FiniteRealization t)
    (v : Vertex (.inl t)) (hv : IsLeaf (.inl t) v) :
    (QuotientGroup.mk (oldTreeCuspDeck D v hv : SL(2,ℝ)) : PSL2) =
      foldGenerator D.geometry.atlas v := by
  rw [D.cusps.lift.projects,oldTreeCuspDeck,D.cusps.lift.equivalence.apply_symm_apply]

/-- The finite atlas slot for each non-origin label is exactly the
coherent deck generator of that folded leaf. -/
theorem old_tree_cusp_deck_eq_atlas {t : FiniteTree} (D : FiniteRealization t)
    (j : Fin (t.1.numLeaves+1)) :
    oldTreeCuspDeck D (D.leafLabels j).val (D.leafLabels j).property =
      D.cusps.atlas.generator (D.cusps.labels ⟨j.val,by omega⟩) := by
  let i : Fin (t.1.numLeaves+2) := ⟨j.val,by omega⟩
  apply D.cusps.lift.equivalence.injective
  apply Subtype.ext
  calc
    _ = (QuotientGroup.mk (oldTreeCuspDeck D (D.leafLabels j).val
        (D.leafLabels j).property : SL(2,ℝ)) : PSL2) := (D.cusps.lift.projects _).symm
    _ = foldGenerator D.geometry.atlas (D.leafLabels j).val := old_tree_cusp_deck_projects D _ _
    _ = (D.cusps.peripheral.generator i : PSL2) := (D.leaf_generator j).symm
    _ = _ := D.cusps.generator_eq i

/-- The original closed-cusp cutoff test follows its actual leaf under
the cyclic change of base frame. The same surface, energy, and area
are used at both presentations of the cusp. -/
theorem old_wp_cycle_cusp_cutoff_iff (F : ClassicalFiniteGeometrySource) (t : FiniteTree)
    (ht : StrictAdmissible 0 t.1 t.2) (v : Vertex (.inl t)) (hv : IsLeaf (.inl t) v)
    (M : NNReal) (a E : ENNReal) :
    let t' := successorFiniteTree t
    let ht' : StrictAdmissible 0 t'.1 t'.2 := (successorCoordinates_free_iff t.1 t.2).mpr ht
    let v' := successorGeometricVertexEquiv t v
    let hv' : IsLeaf (.inl t') v' := (old_wp_cycle_isLeaf_iff t v).mpr hv
    let D := F.realize ⟨t,ht⟩
    let D' := F.realize ⟨t',ht'⟩
    letI := D.cusps.discrete
    letI := D.cusps.free
    letI := D'.cusps.discrete
    letI := D'.cusps.free
    HasOriginalCuspCutoff D.cusps.lift.group (oldTreeCuspDeck D v hv) M a E ↔
      HasOriginalCuspCutoff D'.cusps.lift.group (oldTreeCuspDeck D' v' hv') M a E := by
  let t' := successorFiniteTree t
  let ht' : StrictAdmissible 0 t'.1 t'.2 := (successorCoordinates_free_iff t.1 t.2).mpr ht
  let v' := successorGeometricVertexEquiv t v
  let hv' : IsLeaf (.inl t') v' := (old_wp_cycle_isLeaf_iff t v).mpr hv
  let D := F.realize ⟨t,ht⟩
  let D' := F.realize ⟨t',ht'⟩
  let _ := D.cusps.discrete
  let _ := D.cusps.free
  let _ := D'.cusps.discrete
  let _ := D'.cusps.free
  let Γ := actualGroup D.geometry.atlas D.geometry.holonomy
  let Δ := actualGroup D'.geometry.atlas D'.geometry.holonomy
  obtain ⟨C,hGroup,hLeaves⟩ := old_wp_cycle_holonomy t ht D.geometry.atlas D'.geometry.atlas
  apply original_cusp_cutoff_conjugate_lifts_iff Γ Δ D.cusps.lift D'.cusps.lift C hGroup
  rw [old_tree_cusp_deck_projects,old_tree_cusp_deck_projects]
  exact hLeaves v hv

end WP.V5.CuspOpening
