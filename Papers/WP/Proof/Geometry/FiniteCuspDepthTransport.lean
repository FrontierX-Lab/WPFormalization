import Papers.WP.Proof.Geometry.CuspDepthRayTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicCusps.DepthTransport

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e δ η : ℝ) (hδ : 0 < δ) (hδe : δ ≤ e) (heη : e < η) (hη : η < 1 / 4)

/-- Monotonicity of the original displacement regions, not of auxiliary end labels. -/
theorem classRegion_mono (a b : ℝ) (hab : a ≤ b) (c : ParabolicCuspClass Γ) :
    cuspClassRegionAt Γ a c ⊆ cuspClassRegionAt Γ b c := by
  rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  change dist x ((cuspClassPrimitive Γ c).val.val • x) < 2 * a at hx
  change dist x ((cuspClassPrimitive Γ c).val.val • x) < 2 * b
  linarith

/-- The actual one-cusp two-sided map retains its original signed primitive frame. -/
def classDepthHomeomorph (c : ParabolicCuspClass Γ) : OrbitSurface Γ ≃ₜ OrbitSurface Γ :=
  singleCuspDepthHomeomorph Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
    (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e δ η hδ hδe heη hη

theorem classDepthHomeomorph_fixed (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ)
    (hx : x ∉ cuspClassRegionAt Γ η c) :
    classDepthHomeomorph Γ e δ η hδ hδe heη hη c x = x := by
  rw [cuspClassRegionAt_representative] at hx
  exact singleCuspDepthHomeomorph_fixed Γ _ _ _ _ _ _ e δ η hδ hδe heη hη x hx

theorem classDepthHomeomorph_mem_closure_iff (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ) :
    classDepthHomeomorph Γ e δ η hδ hδe heη hη c x ∈ closure (cuspClassRegionAt Γ η c) ↔
      x ∈ closure (cuspClassRegionAt Γ η c) := by
  rw [cuspClassRegionAt_representative]
  exact singleCuspDepthHomeomorph_mem_closure_iff Γ _ _ _ _ _ _ e δ η hδ hδe heη hη x

/-- Apply only the proved finite disjoint-tail pasting theorem.  Its inputs are the
real one-cusp maps above, and no desired global homeomorphism is an input. -/
theorem exists_joint_depth_homeomorph [Finite (ParabolicCuspClass Γ)] :
    ∃ H : OrbitSurface Γ ≃ₜ OrbitSurface Γ,
      (∀ x, (∀ c, x ∉ cuspClassRegionAt Γ η c) → H x = x) ∧
      (∀ c x, x ∈ closure (cuspClassRegionAt Γ η c) →
        H x = classDepthHomeomorph Γ e δ η hδ hδe heη hη c x) := by
  classical
  let _ := Fintype.ofFinite (ParabolicCuspClass Γ)
  let U := fun c : ParabolicCuspClass Γ => cuspClassRegionAt Γ η c
  let T := fun _ : ParabolicCuspClass Γ => (∅ : Set (OrbitSurface Γ))
  let E := fun c => (classDepthHomeomorph Γ e δ η hδ hδe heη hη c).trans
    ((Homeomorph.Set.univ (OrbitSurface Γ)).symm.trans
      (Homeomorph.setCongr (compl_empty : (∅ : Set (OrbitSurface Γ))ᶜ = univ).symm))
  obtain ⟨H, hfix, hlocal⟩ := PushIn.exists_finiteDisjointPush U T E
    (fun _ => empty_subset _) (cuspClassClosedTails_pairwiseDisjoint Γ η
      ((hδ.trans_le hδe).trans heη) hη)
    (classDepthHomeomorph_fixed Γ e δ η hδ hδe heη hη)
    (fun c x hx => (classDepthHomeomorph_mem_closure_iff Γ e δ η hδ hδe heη hη c x).mpr hx)
    Finset.univ
  have heq : PushIn.finiteAvoidingSet T Finset.univ = univ := by
    ext x
    simp [PushIn.finiteAvoidingSet, T]
  refine ⟨H.trans ((Homeomorph.setCongr heq).trans (Homeomorph.Set.univ _)), ?_, ?_⟩
  · intro x hx
    exact hfix x (fun c _ => hx c)
  · intro c x hx
    exact hlocal c (Finset.mem_univ c) x hx

variable [Finite (ParabolicCuspClass Γ)]

/-- A fixed producer from the finite actual construction, with both inverse and
continuity supplied by that construction. -/
def jointDepthHomeomorph : OrbitSurface Γ ≃ₜ OrbitSurface Γ :=
  (exists_joint_depth_homeomorph Γ e δ η hδ hδe heη hη).choose

theorem jointDepthHomeomorph_fixed (x : OrbitSurface Γ)
    (hx : ∀ c, x ∉ cuspClassRegionAt Γ η c) :
    jointDepthHomeomorph Γ e δ η hδ hδe heη hη x = x :=
  (exists_joint_depth_homeomorph Γ e δ η hδ hδe heη hη).choose_spec.1 x hx

theorem jointDepthHomeomorph_local (c : ParabolicCuspClass Γ) (x : OrbitSurface Γ)
    (hx : x ∈ closure (cuspClassRegionAt Γ η c)) :
    jointDepthHomeomorph Γ e δ η hδ hδe heη hη x =
      classDepthHomeomorph Γ e δ η hδ hδe heη hη c x :=
  (exists_joint_depth_homeomorph Γ e δ η hδ hδe heη hη).choose_spec.2 c x hx

/-- All core points and all end points are treated: outside the finite support,
both thin parts are absent; on each support the genuine height inequality applies. -/
theorem jointDepthHomeomorph_core_iff (x : OrbitSurface Γ) :
    jointDepthHomeomorph Γ e δ η hδ hδe heη hη x ∈ deepParabolicTruncation Γ δ ↔
      x ∈ deepParabolicTruncation Γ e := by
  by_cases hc : ∃ c, x ∈ closure (cuspClassRegionAt Γ η c)
  · obtain ⟨c, hc⟩ := hc
    rw [jointDepthHomeomorph_local Γ e δ η hδ hδe heη hη c x hc]
    rw [cuspClassRegionAt_representative] at hc
    exact singleCuspDepthHomeomorph_core_iff Γ _ _ _ _ _ _ e δ η hδ hδe heη hη x hc
  · have hx : ∀ c, x ∉ cuspClassRegionAt Γ η c := by
      intro c hx
      exact hc ⟨c, subset_closure hx⟩
    rw [jointDepthHomeomorph_fixed Γ e δ η hδ hδe heη hη x hx]
    have hnot (a : ℝ) (ha : a ≤ η) : x ∈ deepParabolicTruncation Γ a := by
      intro hthin
      rw [parabolicThinPart_eq_cuspClassRegions] at hthin
      obtain ⟨c, hxc⟩ := mem_iUnion.mp hthin
      exact hx c (classRegion_mono Γ a η ha c hxc)
    exact iff_of_true (hnot δ (hδe.trans heη.le)) (hnot e heη.le)

/-- Any genuine carrier containing all supporting tails is preserved by this SAME H.
The hypothesis is generic; its actual finite-cut instance is proved in the next source. -/
theorem jointDepthHomeomorph_preserves_set (S : Set (OrbitSurface Γ))
    (hS : ∀ c, closure (cuspClassRegionAt Γ η c) ⊆ S) (x : OrbitSurface Γ) :
    jointDepthHomeomorph Γ e δ η hδ hδe heη hη x ∈ S ↔ x ∈ S := by
  let H := jointDepthHomeomorph Γ e δ η hδ hδe heη hη
  have hfix : ∀ x ∉ S, H x = x := by
    intro x hx
    apply jointDepthHomeomorph_fixed
    intro c hc
    exact hx (hS c (subset_closure hc))
  constructor
  · intro h
    by_contra hx
    exact hx (by rwa [hfix x hx] at h)
  · intro hx
    by_contra hn
    have hi := H.injective (hfix (H x) hn)
    apply hn
    rw [hi]
    exact hx

/-- Whole-cylinder formula in every original class frame. -/
theorem jointDepthHomeomorph_apply_tail (c : ParabolicCuspClass Γ)
    (r : AddCircle (cuspClassShift Γ c) × Ici (cuspCutHeight (cuspClassShift Γ c) η)) :
    jointDepthHomeomorph Γ e δ η hδ hδe heη hη
      (actualClosedTailHomeomorph Γ (cuspClassPrimitive Γ c).val
        (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
        (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) η
        ((hδ.trans_le hδe).trans heη) hη r).val =
      actualCylinderInclusion Γ (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c)
        (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
        (r.1, rayScale (cuspCutHeight (cuspClassShift Γ c) η)
          ((cuspCutHeight (cuspClassShift Γ c) δ - cuspCutHeight (cuspClassShift Γ c) η) /
           (cuspCutHeight (cuspClassShift Γ c) e - cuspCutHeight (cuspClassShift Γ c) η))
          r.2.val) := by
  rw [jointDepthHomeomorph_local Γ e δ η hδ hδe heη hη c]
  · exact singleCuspDepthHomeomorph_apply_tail Γ _ _ _ _ _ _ e δ η hδ hδe heη hη r
  · rw [cuspClassRegionAt_representative]
    exact (actualClosedTailHomeomorph Γ _ _ _ _ _ _ η
      ((hδ.trans_le hδe).trans heη) hη r).property

end WP.Geometry.HyperbolicCusps.DepthTransport
