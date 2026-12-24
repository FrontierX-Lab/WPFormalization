import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalEvent

/-! In compact time windows the first-contact relation has compact graph for any set of labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)

def walls (W : Set (BoundaryWall U)) := {z | ∃ j ∈ W, z ∈ j.val}

theorem closed_walls (hb : LocallyGeodesicBoundary U) (W : Set (BoundaryWall U)) :
    IsClosed (walls W) := by
  apply isClosed_of_closure_subset
  intro z hz
  have hs : walls W ⊆ frontier U := by
    rintro x ⟨j, _, hj⟩
    exact j.property.choose_spec.2 hj
  have hz' := closure_minimal hs isClosed_frontier hz
  rw [← boundaryWall_union U hb] at hz'
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
  obtain ⟨P, hP, h⟩ := j.property
  rw [← hP] at hj
  obtain ⟨s, rfl⟩ := hj
  obtain ⟨V, hV, hv, he⟩ := boundaryLine_local U hb P (hP ▸ h) s
  obtain ⟨y, hy, k, hk, hyk⟩ := mem_closure_iff.mp hz V hV hv
  have hyj := (he.subset ⟨hy, hs ⟨k, hk, hyk⟩⟩).2
  rw [hP] at hyj
  have hjk : j = k :=
    by_contra fun h' => Set.disjoint_left.mp (boundaryWall_disjoint U hb j k h') hyj hyk
  exact ⟨j, hjk ▸ hk, hP ▸ mem_range_self s⟩

def visits (K : Set ℝ) (T : ℝ) (g : G) : Set (ℝ × ℝ) :=
  {p | p ∈ K ×ˢ Icc 0 T ∧ ∃ t ∈ Icc 0 p.2, g • ray o ho i p.1 t = ray o ho i p.1 p.2}

theorem compact_visits (K : Set ℝ) (hK : IsCompact K) (T : ℝ) (g : G) :
    IsCompact (visits o ho i K T g) := by
  let F (p : (ℝ × ℝ) × ℝ) := g • ray o ho i p.1.1 p.2
  let M (p : (ℝ × ℝ) × ℝ) := ray o ho i p.1.1 p.1.2
  let q : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p => (p.1.1, p.2)
  have hq : Continuous q := by unfold q; fun_prop
  have hF : Continuous F := ((ray_continuous o ho i).comp hq).const_smul g
  have hM : Continuous M := (ray_continuous o ho i).comp
    (continuous_fst (X := ℝ × ℝ) (Y := ℝ))
  have hh : IsClosed {p : (ℝ × ℝ) × ℝ | p.2 ≤ p.1.2 ∧ F p = M p} :=
    (isClosed_le continuous_snd (continuous_snd.comp continuous_fst)).inter (isClosed_eq hF hM)
  have hc := (((hK.prod (isCompact_Icc (a := 0) (b := T))).prod
    (isCompact_Icc (a := 0) (b := T))).inter_right hh).image continuous_fst
  convert hc using 1
  ext p
  constructor
  · rintro ⟨hp, t, ht, h⟩
    exact ⟨(p, t), ⟨⟨hp, ht.1, ht.2.trans hp.2.2⟩, ht.2, h⟩, rfl⟩
  rintro ⟨⟨p, t⟩, ⟨⟨hp, ht⟩, htp, h⟩, rfl⟩
  exact ⟨hp, t, ⟨ht.1, htp⟩, h⟩

theorem compact_events [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hb : LocallyGeodesicBoundary U) (W : Set (BoundaryWall U))
    (K : Set ℝ) (hK : IsCompact K) (T : ℝ) :
    IsCompact (bounded (event hG o ho i) W K T) := by
  let S := K ×ˢ Icc 0 T
  let B := (fun p : ℝ × ℝ => ray o ho i p.1 p.2) '' S
  let V := {j ∈ W | i ≠ j}
  have hS : IsCompact S := hK.prod isCompact_Icc
  have hB : IsCompact B := hS.image (ray_continuous o ho i)
  let F := {g : G | move hG g i ∈ V ∧ (visits o ho i K T g).Nonempty}
  have hF : F.Finite := by
    apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hB hB).subset
    rintro g ⟨_, p, hp, t, ht, he⟩
    have hu : (p.1, t) ∈ S := ⟨hp.1, ht.1, ht.2.trans hp.2.2⟩
    exact ⟨ray o ho i p.1 p.2, ⟨_, mem_image_of_mem _ hu, he⟩, mem_image_of_mem _ hp⟩
  have h₀ := hS.inter_right ((closed_walls hb V).preimage (ray_continuous o ho i))
  have h₁ := hF.isCompact_biUnion (fun g _ => compact_visits o ho i K hK T g)
  convert h₀.union h₁ using 1
  ext p
  constructor
  · rintro ⟨hp, ht, j, hj, hn, hv, h⟩
    rcases h with h|⟨g, rfl, t, ht', htv, he⟩
    · exact Or.inl ⟨⟨hp, hv, ht⟩, j, ⟨hj, hn⟩, h⟩
    have hu : p ∈ visits o ho i K T g := ⟨⟨hp, hv, ht⟩, t, ⟨ht', htv.le⟩, he⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨g, ⟨⟨hj, hn⟩, p, hu⟩, hu⟩)
  rintro (⟨hp, j, hj, h⟩|h)
  · exact ⟨hp.1, hp.2.2, j, hj.1, hj.2, hp.2.1, Or.inl h⟩
  obtain ⟨g, hg, hp, t, ht, he⟩ := mem_iUnion₂.mp h
  have hl : t < p.2 := by
    apply lt_of_le_of_ne ht.2
    intro hu
    rw [hu] at he
    have hge : g = 1 := IsCancelSMul.right_cancel _ _ _ (he.trans (one_smul _ _).symm)
    exact hg.1.2 (by rw [hge]; apply Subtype.ext; simp [move, wallTranslate])
  exact ⟨hp.1, hp.2.2, _, hg.1.1, hg.1.2, hp.2.1, Or.inr ⟨g, rfl, t, ht.1, hl, he⟩⟩

end WP.Geometry.HyperbolicGaps.Normal
