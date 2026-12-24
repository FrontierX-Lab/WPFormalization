import Papers.WP.Proof.Geometry.ActualOpenSideProjectionFibers

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.RetainedSides

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ) (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})


include hf in
/-- The two REAL cutpoints at each original ideal vertex; true=next/left, false=prev/right.
The points are the already defined native finite endpoints, not a model corner catalog. -/
def actualTruncationCutPoint (a : ActualIdealIndex Γ o F hD × Bool) : ℍ :=
  if a.2 then retainedSideStartPoint Γ o F hD P q δ hq hδ hf a.1 else
    retainedSideFinishPoint Γ o F hD P q δ hq hδ hf
      ((finRotate (dirichletVertices Γ o F).card).symm a.1)

include hf in
/-- Every real cutpoint is the corresponding endpoint of the already established
original positively oriented actual horocycle arc. -/
theorem actualCutPoint_mem_corner_arc (a : ActualIdealIndex Γ o F hD × Bool) :
    actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a ∈ range
      (framedHorocycleArc (P a.1) (actualHorocycleHeight (q a.1) δ)
        (actualHorocycleHeight_pos (q a.1) δ (hq a.1) hδ)
        (idealCornerLeft Γ o F hD a.1 (P a.1)) (idealCornerRight Γ o F hD a.1 (P a.1))) := by
  rcases a with ⟨i, b⟩
  cases b
  · exact ⟨0, (ideal_corner_previous_endpoint Γ o F hD P q δ hq hδ hf i).symm⟩
  · exact ⟨1, (ideal_corner_next_endpoint Γ o F hD P q δ hq hδ hf i).symm⟩

include hf hpole hhigh havoid hdisj hcut in
/-- All REAL cutpoints belong to the SAME original D and intrinsic δ core. -/
theorem actualCutPoint_mem_cell_and_core (a : ActualIdealIndex Γ o F hD × Bool) :
    actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a ∈ dirichletCell Γ o ∧
      OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a) ∈
        deepParabolicTruncation Γ δ := by
  have hh : actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a ∈ actualTruncatedCell Γ o δ := by
    rcases a with ⟨i, b⟩
    cases b
    · exact (retainedSideFinishPoint_mem Γ o F hD P q δ hq hδ hf hpole hhigh havoid
        hdisj hcut ((finRotate (dirichletVertices Γ o F).card).symm i)).2
    · exact (retainedSideStartPoint_mem Γ o F hD P q δ hq hδ hf hpole hhigh havoid
        hdisj hcut i).2
  exact hh

include hf hpole hhigh havoid in
/-- True next/left cuts lie on their ORIGINAL OPEN edge. -/
theorem actualCutPoint_left_open_edge (i : ActualIdealIndex Γ o F hD) :
    klein (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, true)) ∈
      openSegment ℝ (orderedDirichletVertex Γ o F hD i)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) := by
  have hh := (actual_ideal_cut_endpoints Γ hf o F hD i (P i) (q i) δ (hq i) hδ
    (hpole i) (hhigh i) (havoid i)).2.2.1
  change klein (retainedSideStartPoint Γ o F hD P q δ hq hδ hf i) ∈ _
  rw [klein_retainedSideStartPoint]
  simpa only [retainedSideStart, dite_eq_left i.property] using hh

include hf hpole hhigh havoid in
/-- True previous/right cuts lie on their ORIGINAL OPEN previous edge, including wrap. -/
theorem actualCutPoint_right_open_edge (i : ActualIdealIndex Γ o F hD) :
    klein (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, false)) ∈
      openSegment ℝ
        (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i))
        (orderedDirichletVertex Γ o F hD i) := by
  have hh := (actual_ideal_cut_endpoints Γ hf o F hD i (P i) (q i) δ (hq i) hδ
    (hpole i) (hhigh i) (havoid i)).2.2.2
  change klein (retainedSideFinishPoint Γ o F hD P q δ hq hδ hf
    ((finRotate (dirichletVertices Γ o F).card).symm i)) ∈ _
  rw [klein_retainedSideFinishPoint]
  simpa only [retainedSideFinish, Equiv.apply_symm_apply, dite_eq_left i.property] using hh

include hf hpole in
/-- Both physical cutpoints at one ideal pole are distinct, by true positive strip width. -/
theorem actualCutPoint_left_ne_right (i : ActualIdealIndex Γ o F hD) :
    actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, true) ≠
      actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, false) := by
  have hi := framedHorocycleArc_injective (P i) _
    (actualHorocycleHeight_pos (q i) δ (hq i) hδ) _ _
    (exists_ideal_corner_high_strip Γ hf o F hD i (P i) (hpole i)).1
  intro he
  have he' : framedHorocycleArc (P i) _ _
      (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i)) 1 =
    framedHorocycleArc (P i) _ _
      (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i)) 0 :=
    (ideal_corner_next_endpoint Γ o F hD P q δ hq hδ hf i).symm.trans
      (he.trans (ideal_corner_previous_endpoint Γ o F hD P q δ hq hδ hf i))
  have hx := congrArg Subtype.val (hi he')
  norm_num at hx

include hf hpole hdisj in
/-- ALL 2*Ni real cutpoints are physically distinct: actual disjoint closed cusp caps
separate different ideal poles, while genuine positive width separates each pole's ends. -/
theorem actualTruncationCutPoint_injective :
    Function.Injective (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf) := by
  intro a b he
  have hab : a.1=b.1 := by
    by_contra hne
    have hd := pairwise_disjoint_horocycle_cut_arcs Γ o F hD P q δ hq hδ hdisj hne
    exact disjoint_left.mp hd (actualCutPoint_mem_corner_arc Γ o F hD P q δ hq hδ hf a)
      (he ▸ actualCutPoint_mem_corner_arc Γ o F hD P q δ hq hδ hf b)
  rcases a with ⟨i, e⟩
  rcases b with ⟨j, f⟩
  dsimp only at hab
  subst j
  cases e <;> cases f
  · rfl
  · exact False.elim (actualCutPoint_left_ne_right Γ o F hD P q δ hq hδ hf
      hpole i he.symm)
  · exact False.elim (actualCutPoint_left_ne_right Γ o F hD P q δ hq hδ hf
      hpole i he)
  · rfl

/-- The ACTUAL inverse side action preserves ideal type at the true next paired corner. -/
theorem ideal_next_paired_norm_iff (j : Fin (dirichletVertices Γ o F).card) :
    ‖orderedDirichletVertex Γ o F hD
      (finRotate (dirichletVertices Γ o F).card (actualEdgePairing Γ hf o F hD j))‖ = 1 ↔
    ‖orderedDirichletVertex Γ o F hD j‖ = 1 := by
  rw [← (actualEdgePairing_endpoints_reverse Γ hf o F hD j).1]
  exact kleinAction_norm_one_iff _
    (dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD j).2)

/-- Restrict the ACTUAL ν=next*edgePairing permutation to the original ideal vertices. -/
def actualIdealNext : ActualIdealIndex Γ o F hD ≃ ActualIdealIndex Γ o F hD := by
  let ν := finRotate (dirichletVertices Γ o F).card * actualEdgePairing Γ hf o F hD
  have ht (j) : ‖orderedDirichletVertex Γ o F hD (ν j)‖ = 1 ↔
      ‖orderedDirichletVertex Γ o F hD j‖ = 1 := ideal_next_paired_norm_iff Γ o F hD hf j
  exact {
    toFun := fun i => ⟨ν i, (ht i).mpr i.property⟩
    invFun := fun i => ⟨ν.symm i, (ht (ν.symm i)).mp (by rw [ν.apply_symm_apply]; exact i.property)⟩
    left_inv := fun i => Subtype.ext (ν.symm_apply_apply i)
    right_inv := fun i => Subtype.ext (ν.apply_symm_apply i) }

include hf hpole hhigh havoid hdisj hcut in
/-- The TRUE side label maps a real left cut to the real right cut at its ACTUAL ν
successor, at the SAME intrinsic δ despite independently chosen native cusp frames. -/
theorem actual_left_cut_pairing (i : ActualIdealIndex Γ o F hD) :
    (actualEdgeLabel Γ hf o F hD i)⁻¹ •
        actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, true) =
      actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (actualIdealNext Γ o F hD hf i, false) := by
  change (actualEdgeLabel Γ hf o F hD i)⁻¹ •
      retainedSideStartPoint Γ o F hD P q δ hq hδ hf i =
    retainedSideFinishPoint Γ o F hD P q δ hq hδ hf
      ((finRotate (dirichletVertices Γ o F).card).symm
        (finRotate (dirichletVertices Γ o F).card (actualEdgePairing Γ hf o F hD i)))
  rw [Equiv.symm_apply_apply]
  exact (actual_retained_named_endpoints_reverse Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut i).1


include hf hpole hhigh havoid hdisj hcut in
/-- The ACTUAL projection fiber of a real left cut contains exactly itself and the
opposite-bit right cut at its true ν-successor. This is proved from true group fibers. -/
theorem actual_left_cut_projection_iff (i : ActualIdealIndex Γ o F hD)
    (a : ActualIdealIndex Γ o F hD × Bool) :
    OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, true)) =
      OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a) ↔
      a=(i, true) ∨ a=(actualIdealNext Γ o F hD hf i, false) := by
  rw [open_side_projection_eq_iff Γ hf o F hD i _
    (actualCutPoint_left_open_edge Γ o F hD P q δ hq hδ hf hpole hhigh havoid i) _
    (actualCutPoint_mem_cell_and_core Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut a).1,
    actual_left_cut_pairing Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut i]
  have hi := actualTruncationCutPoint_injective Γ o F hD P q δ hq hδ hf hpole hdisj
  exact or_congr hi.eq_iff hi.eq_iff

include hf hpole hhigh havoid hdisj hcut in
/-- There are no additional identifications between projected LEFT cuts. -/
theorem actual_left_cut_projection_injective : Function.Injective
    (fun i : ActualIdealIndex Γ o F hD => OrbitSurface.projection Γ
      (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, true))) := by
  intro i j he
  rcases (actual_left_cut_projection_iff Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut i (j, true)).mp he with hij | hij
  · exact (congrArg Prod.fst hij).symm
  · have hh := congrArg Prod.snd hij
    cases hh

/-- The real ideal-index representative selected by the proved geometric pairing.
This is derived from the actual ν permutation; no pairing table or count is input. -/
def actualCutRepresentative (a : ActualIdealIndex Γ o F hD × Bool) : ActualIdealIndex Γ o F hD :=
  if a.2 then a.1 else (actualIdealNext Γ o F hD hf).symm a.1

include hf hpole hhigh havoid hdisj hcut in
/-- Every actual projected cut equals the projection of its actual LEFT representative. -/
theorem actualCutPoint_projection_representative (a : ActualIdealIndex Γ o F hD × Bool) :
    OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a) =
      OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf
        (actualCutRepresentative Γ o F hD hf a, true)) := by
  rcases a with ⟨i, b⟩
  cases b
  · have hh := congrArg (OrbitSurface.projection Γ)
      (actual_left_cut_pairing Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
        ((actualIdealNext Γ o F hD hf).symm i))
    rw [OrbitSurface.projection_smul, Equiv.apply_symm_apply] at hh
    exact hh.symm
  · rfl

include hf hpole hhigh havoid hdisj hcut in
/-- Complete actual cutpoint projection fibers, equivalent to the REAL opposite-bit
side pairing. Equality is determined by the actual ν-left representative, not postulated. -/
theorem actual_cut_projection_eq_iff (a b : ActualIdealIndex Γ o F hD × Bool) :
    OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a) =
      OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf b) ↔
      actualCutRepresentative Γ o F hD hf a=actualCutRepresentative Γ o F hD hf b := by
  rw [actualCutPoint_projection_representative Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut a,
    actualCutPoint_projection_representative Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut b]
  exact (actual_left_cut_projection_injective Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut).eq_iff

/-- The actual FINITE set of projected real cutpoints on the original quotient. -/
def actualProjectedCutPoints : Finset (OrbitSurface Γ) := by
  classical
  exact Finset.univ.image (fun a : ActualIdealIndex Γ o F hD × Bool =>
    OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a))

include hf hpole hhigh havoid hdisj hcut in
open Classical in
/-- The projected full cut set is precisely its actual LEFT image, with no multiplicity. -/
theorem actualProjectedCutPoints_eq_left : actualProjectedCutPoints Γ o F hD P q δ hq hδ hf =
    Finset.univ.image (fun i : ActualIdealIndex Γ o F hD => OrbitSurface.projection Γ
      (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf (i, true))) := by
  classical
  ext x
  constructor
  · rintro hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨actualCutRepresentative Γ o F hD hf a, Finset.mem_univ _,
      (actualCutPoint_projection_representative Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut a).symm⟩
  · rintro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, rfl⟩

include hf hpole hhigh havoid hdisj hcut in
/-- The true projected cut cardinal is Ni, from a proved bijective actual left-cut
catalog. It is not an abstract cell count or a structure field. -/
theorem card_actualProjectedCutPoints :
    (actualProjectedCutPoints Γ o F hD P q δ hq hδ hf).card =
      Fintype.card (ActualIdealIndex Γ o F hD) := by
  classical
  rw [actualProjectedCutPoints_eq_left Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut]
  exact (Finset.card_image_of_injective _ (actual_left_cut_projection_injective
    Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)).trans (Finset.card_univ)

include hf hpole hdisj in
open Classical in
/-- Before quotienting there really are 2*Ni distinct finite cutpoints in H2. -/
theorem card_actualPhysicalCutPoints :
    (Finset.univ.image (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf)).card =
      2*Fintype.card (ActualIdealIndex Γ o F hD) := by
  classical
  rw [Finset.card_image_of_injective _
    (actualTruncationCutPoint_injective Γ o F hD P q δ hq hδ hf hpole hdisj),
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  omega

end WP.Geometry.HyperbolicDirichlet
