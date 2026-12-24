import Papers.WP.Proof.Geometry.BoundaryOutsidePingPong
import Mathlib.Data.List.Chain

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial

lemma invariant_smul_image (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (g : Γ) : (fun x : ℍ => (g : SL(2, ℝ)) • x) '' C = C := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hi g x hx
  · intro x hx
    exact ⟨(g : SL(2, ℝ))⁻¹ • x, hi g⁻¹ x hx, smul_inv_smul _ _⟩

lemma invariant_interior_smul (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (g : Γ) (x : ℍ) (hx : x ∈ interior C) : (g : SL(2, ℝ)) • x ∈ interior C := by
  have hh := (Homeomorph.smul (g : SL(2, ℝ))).image_interior C
  change (fun y : ℍ => (g : SL(2, ℝ)) • y) '' interior C =
    interior ((fun y : ℍ => (g : SL(2, ℝ)) • y) '' C) at hh
  rw [invariant_smul_image Γ C hi g] at hh
  exact hh ▸ mem_image_of_mem _ hx

/-- This is the actual image of the entire wall, not a permutation of chosen frame names. -/
def wallTranslate (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (g : Γ) (i : BoundaryWall C) : BoundaryWall C := by
  refine ⟨(fun x : ℍ => (g : SL(2, ℝ)) • x) '' i.val, ?_⟩
  obtain ⟨P, hP, hp⟩ := i.property
  refine ⟨g * P, ?_, ?_⟩
  · rw [← hP]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨conjugateAxis P t, mem_range_self t, by simp only [conjugateAxis, mul_smul]⟩
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, by simp only [conjugateAxis, mul_smul]⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hh := (Homeomorph.smul (g : SL(2, ℝ))).image_frontier C
    change (fun y : ℍ => (g : SL(2, ℝ)) • y) '' frontier C =
      frontier ((fun y : ℍ => (g : SL(2, ℝ)) • y) '' C) at hh
    rw [invariant_smul_image Γ C hi g] at hh
    exact hh ▸ mem_image_of_mem _ (hp hx)

lemma wallTranslate_inverse (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (g : Γ) (i : BoundaryWall C) :
    wallTranslate Γ C hi g⁻¹ (wallTranslate Γ C hi g i) = i := by
  apply Subtype.ext
  change (fun x : ℍ => (g : SL(2, ℝ))⁻¹ • x) ''
    ((fun x : ℍ => (g : SL(2, ℝ)) • x) '' i.val) = i.val
  rw [← image_comp]
  simp only [Function.comp_def, inv_smul_smul, image_id']

lemma wallTranslate_bijective (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (g : Γ) : Function.Bijective (wallTranslate Γ C hi g) := by
  constructor
  · intro i j he
    have hh := congrArg (wallTranslate Γ C hi g⁻¹) he
    simpa only [wallTranslate_inverse] using hh
  · intro j
    refine ⟨wallTranslate Γ C hi g⁻¹ j, ?_⟩
    simpa only [inv_inv] using wallTranslate_inverse Γ C hi g⁻¹ j

lemma wallTranslate_frame_axis (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (g : Γ) (i : BoundaryWall C) :
    range (conjugateAxis (g * wallFrame C o ho i)) =
      range (conjugateAxis (wallFrame C o ho (wallTranslate Γ C hi g i))) := by
  rw [(wallFrame_spec C o ho (wallTranslate Γ C hi g i)).1]
  change range (conjugateAxis (g * wallFrame C o ho i)) =
    (fun x : ℍ => (g : SL(2, ℝ)) • x) '' i.val
  rw [← (wallFrame_spec C o ho i).1]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨conjugateAxis (wallFrame C o ho i) t, mem_range_self t,
      by simp only [conjugateAxis, mul_smul]⟩
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by simp only [conjugateAxis, mul_smul]⟩

/-- Literal covariance for the actual stabilizer, without any plus/minus ambiguity. -/
theorem wallReflection_covariant (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (g : Γ) (i : BoundaryWall C) :
    wallReflection C o ho (wallTranslate Γ C hi g i) =
      Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)) * wallReflection C o ho i *
        (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)))⁻¹ := by
  have hp : 0 < ((g * wallFrame C o ho i)⁻¹ • ((g : SL(2, ℝ)) • o)).re := by
    simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using (wallFrame_spec C o ho i).2
  have hq := wall_interior_positive C hconv o ho (wallTranslate Γ C hi g i)
    ((g : SL(2, ℝ)) • o) (invariant_interior_smul Γ C hi g o ho)
  have he := reflectionLift_frame_independent _ _ (wallTranslate_frame_axis Γ C hi o ho g i)
    ((g : SL(2, ℝ)) • o) hp hq
  exact he.symm.trans (reflectionLift_covariant _ _)

theorem wallOutside_covariant (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (g : Γ) (i : BoundaryWall C) (x : ℍ) :
    (g : SL(2, ℝ)) • x ∈ wallOutside C o ho (wallTranslate Γ C hi g i) ↔
      x ∈ wallOutside C o ho i := by
  have hp : 0 < ((g * wallFrame C o ho i)⁻¹ • ((g : SL(2, ℝ)) • o)).re := by
    simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using (wallFrame_spec C o ho i).2
  have hq := wall_interior_positive C hconv o ho (wallTranslate Γ C hi g i)
    ((g : SL(2, ℝ)) • o) (invariant_interior_smul Γ C hi g o ho)
  have he := same_axis_positive_negative_iff _ _ (wallTranslate_frame_axis Γ C hi o ho g i)
    ((g : SL(2, ℝ)) • o) hp hq ((g : SL(2, ℝ)) • x)
  simpa only [wallOutside, mem_ofPred_eq, mul_inv_rev, mul_smul, inv_smul_smul] using he.symm

/-- Evaluation is the actual GL product of the original wall reflection matrices. -/
def wallWord (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) (w : List (BoundaryWall C)) :
    GL (Fin 2) ℝ := (w.map (wallReflection C o ho)).prod

/-- No cardinality hypothesis: all nonempty reduced words move the genuine entire interior. -/
theorem wallWord_pingpong (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (w : List (BoundaryWall C))
    (hw : List.IsChain (fun a b => a ≠ b) (i :: w)) (x : ℍ) (hx : x ∈ interior C) :
    wallWord C o ho (i :: w) • x ∈ wallOutside C o ho i := by
  induction w generalizing i with
  | nil =>
    simpa only [wallWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one] using wallReflection_interior C hconv o ho i ⟨x, hx, rfl⟩
  | cons j w ih =>
    have hh := List.isChain_cons_cons.mp hw
    have ht := ih j hh.2
    have hpp := wallReflection_pingpong C hc hconv hgeo o ho i j hh.1
      ⟨wallWord C o ho (j :: w) • x, ht, rfl⟩
    simpa only [wallWord, List.map_cons, List.prod_cons, mul_smul] using hpp

theorem wallWord_not_mem_domain (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (w : List (BoundaryWall C))
    (hw : List.IsChain (fun a b => a ≠ b) (i :: w)) (x : ℍ) (hx : x ∈ interior C) :
    wallWord C o ho (i :: w) • x ∉ C := by
  exact fun hy => Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i)
    (wallWord_pingpong C hc hconv hgeo o ho i w hw x hx) hy

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain Axial PrimitiveAxisBridge

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Each complete original C wall is a member of the old deduplicated actual cut-lift family. -/
lemma actual_boundaryWall_mem_liftLines (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (i : BoundaryWall (pieceDomain Δ F z)) :
    i.val ∈ liftLines Δ F := by
  obtain ⟨P, hP, hp⟩ := i.property
  let x := conjugateAxis P 0
  have hx : x ∈ frontier (pieceDomain Δ F z) := hp (hP ▸ mem_range_self 0)
  obtain ⟨c, γ, r, hc, _hr, hxL, _hneg, _hgerm⟩ :=
    pieceDomain_full_halfplane_germ Δ F hs hd z hz x hx
  have hwhole := cut_lift_whole_frontier Δ F hs hd z hz c hc γ x
    ((axisLift_eq_normalized Δ c γ).symm ▸ hxL) hx
  have he := boundaryLine_eq_of_meet _ (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    P (liftFrame Δ c γ) (hP ▸ hp) ((axisLift_eq_normalized Δ c γ) ▸ hwhole)
    ⟨x, mem_range_self 0, hxL⟩
  exact ⟨c, hc, γ, hP.symm.trans (he.trans (axisLift_eq_normalized Δ c γ).symm)⟩

lemma actual_boundaryWalls_locallyFinite (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    LocallyFinite (fun i : BoundaryWall (pieceDomain Δ F z) => i.val) := by
  let f : BoundaryWall (pieceDomain Δ F z) → liftLines Δ F :=
    fun i => ⟨i.val, actual_boundaryWall_mem_liftLines Δ F hs hd z hz i⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Subtype.ext (congrArg (fun L : liftLines Δ F => L.val) he)
  exact (liftLines_locallyFinite Δ F).comp_injective hf

/-- All wall data and ping-pong are produced on the SAME original cut component and stabilizer.
The normal root supplies its interior point internally and permits zero, one or two walls. -/
theorem actual_cut_reflection_pingpong (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    ∃ ho : z ∈ interior (pieceDomain Δ F z),
      let C := pieceDomain Δ F z
      let Γ := pieceGroup Δ F z
      let R := wallReflection C z ho
      let O := wallOutside C z ho
      (⋃ i : BoundaryWall C, i.val) = frontier C ∧
      LocallyFinite (fun i : BoundaryWall C => i.val) ∧
      (∀ i, (R i).det = -1 ∧ R i * R i = 1) ∧
      (∀ i, Disjoint (O i) C) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) ∧
      (∀ g : Γ, Function.Bijective (wallTranslate Γ C (pieceDomain_invariant Δ F z) g)) ∧
      (∀ (g : Γ) i, R (wallTranslate Γ C (pieceDomain_invariant Δ F z) g i) =
        Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)) * R i *
          (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)))⁻¹) ∧
      (∀ (g : Γ) i x, (g : SL(2, ℝ)) • x ∈
        O (wallTranslate Γ C (pieceDomain_invariant Δ F z) g i) ↔ x ∈ O i) ∧
      (∀ i j, i ≠ j → (fun x : ℍ => R i • x) '' O j ⊆ O i) ∧
      (∀ i, (fun x : ℍ => R i • x) '' interior C ⊆ O i) ∧
      (∀ i w, List.IsChain (fun a b => a ≠ b) (i :: w) →
        ∀ x ∈ interior C, wallWord C z ho (i :: w) • x ∈ O i ∧
          wallWord C z ho (i :: w) • x ∉ C) ∧
      (∀ (g : Γ) x, x ∈ interior C → (g : SL(2, ℝ)) • x ∈ interior C) := by
  have ho : z ∈ interior (pieceDomain Δ F z) := by
    rw [pieceDomain_interior_eq_component Δ F z hz]
    exact mem_cutComponent Δ F z hz
  let C := pieceDomain Δ F z
  have hc := pieceDomain_closed Δ F z
  have hconv := pieceDomain_geodesicallyConvex Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  refine ⟨ho, boundaryWall_union C hgeo,
    actual_boundaryWalls_locallyFinite Δ F hs hd z hz, ?_, wallOutside_disjoint_domain C hconv z ho,
    wallOutside_pairwise_disjoint C hc hconv hgeo z ho,
    wallTranslate_bijective _ _ _, wallReflection_covariant _ _ _ hconv z ho,
    wallOutside_covariant _ _ _ hconv z ho, wallReflection_pingpong C hc hconv hgeo z ho,
    wallReflection_interior C hconv z ho, ?_,
    invariant_interior_smul _ _ (pieceDomain_invariant Δ F z)⟩
  · intro i
    exact ⟨reflectionLift_det _, reflectionLift_sq _⟩
  · intro i w hw x hx
    exact ⟨wallWord_pingpong C hc hconv hgeo z ho i w hw x hx,
      wallWord_not_mem_domain C hc hconv hgeo z ho i w hw x hx⟩

end WP.Geometry.HyperbolicModel.FiniteCut
