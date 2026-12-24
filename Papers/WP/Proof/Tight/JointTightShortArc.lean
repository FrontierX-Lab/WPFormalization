import Papers.WP.Proof.Tight.JointTightTurn
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives

/-! The shortest arc between different orbits of lifted walls is embedded. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightShortArc
open Set Function Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.ParabolicCut WP.V5.Local.CoreSL
open WP.V5.Stage1.FirstExteriorArc WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : SurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis Γ) (ha : IsSimpleCut Γ A)
    (N : Subgroup (Deck Γ)) [N.Normal]
local notation "W" => LiftedWall Γ A
local notation "M" => moveWall Γ A

def Apart (C D : W) : Prop := ∀ d ∈ N, (M) d C ≠ D

lemma move_one (C : W) : (M) 1 C = C := by
  apply Subtype.ext
  simp [moveWall]

lemma compose (u v : Deck Γ) (C : W) : (M) (u * v) C = (M) u ((M) v C) := by
  apply Subtype.ext
  simp only [moveWall, Subgroup.coe_mul, mul_smul, image_image]

omit [N.Normal] in
lemma symmetric {C D : W} (h : Apart A N C D) : Apart A N D C := by
  intro d hd he
  apply h d⁻¹ (N.inv_mem hd)
  rw [← he, ← compose, inv_mul_cancel, move_one]

omit [N.Normal] in
lemma alternative {C D : W} (h : Apart A N C D) (E : W) :
    Apart A N C E ∨ Apart A N E D := by
  by_cases h₁ : Apart A N C E
  · exact Or.inl h₁
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ N, (M) d C = E := by
    unfold Apart at h₁
    push Not at h₁
    exact h₁
  exact Or.inr fun u hu he => h (u*d) (N.mul_mem hu hd) ((compose A u d C).trans he)

lemma invariant {C D : W} (h : Apart A N C D) (g : Deck Γ) :
    Apart A N ((M) g C) ((M) g D) := by
  intro u hu he
  have hk : g⁻¹ * u * g ∈ N := by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem (inferInstance : N.Normal) u hu g⁻¹
  apply h _ hk
  rw [compose, compose, he, ← compose, inv_mul_cancel, move_one]

def localPairs (K : Set ℍ) (B : ℝ) : Set (ℍ × ℍ) :=
  {p | p.1 ∈ K ∧ p.2 ∈ cthickening B K ∧
    ∃ C D : W, Apart A N C D ∧ p.1 ∈ C.val ∧ p.2 ∈ D.val}

omit [N.Normal] in
lemma compact (K : Set ℍ) (hK : IsCompact K) (B : ℝ) :
    IsCompact (localPairs A N K B) := by
  let I : Set (W × W) :=
    {z | Apart A N z.1 z.2 ∧ (z.1.val ∩ K).Nonempty ∧ (z.2.val ∩ cthickening B K).Nonempty}
  have hI : I.Finite := by
    have hl := native_lifted_walls_finite_meeting_compact Γ A K hK
    have hr := native_lifted_walls_finite_meeting_compact Γ A (cthickening B K) hK.cthickening
    exact (hl.prod hr).subset (fun _ h => ⟨h.2.1, h.2.2⟩)
  have he : localPairs A N K B = (K ×ˢ cthickening B K) ∩
      ⋃ z ∈ I, z.1.val ×ˢ z.2.val := by
    apply Set.Subset.antisymm
    · rintro p ⟨hx, hy, C, D, hcd, hC, hD⟩
      exact ⟨⟨hx, hy⟩, mem_iUnion₂.mpr ⟨(C,D),
        ⟨hcd, ⟨_, hC, hx⟩, ⟨_, hD, hy⟩⟩, hC, hD⟩⟩
    intro p hp
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp hp.2
    exact ⟨hp.1.1, hp.1.2, _, _, hz.1, h.1, h.2⟩
  rw [he]
  apply (hK.prod hK.cthickening).inter_right
  exact hI.isClosed_biUnion fun z _ =>
    (native_lifted_wall_closed Γ A z.1).prod (native_lifted_wall_closed Γ A z.2)

lemma localize (B : ℝ) (C D : W) (h : Apart A N C D)
    (x y : ℍ) (hx : x ∈ C.val) (hy : y ∈ D.val) (hb : dist x y ≤ B) :
    ∃ p ∈ localPairs A N (cutRepresentatives Γ A) B, dist p.1 p.2 = dist x y := by
  have hx' : x ∈ projection Γ ⁻¹' downstairsCut Γ A := by
    rw [preimage_downstairsCut_eq_liftedWalls]
    exact mem_iUnion.mpr ⟨C, hx⟩
  obtain ⟨z, hz, g, hg⟩ := cut_point_representative Γ A x hx'
  let d := g⁻¹
  have he : (d : PSL2) • x = z := by rw [← hg]; exact inv_smul_smul (g : PSL2) _
  have hl : dist z ((d : PSL2) • y) = dist x y := by
    rw [← he]
    exact (isometry_smul ℍ (d : PSL2)).dist_eq x y
  exact ⟨(z, (d : PSL2) • y), ⟨hz,
    mem_cthickening_of_dist_le _ z B _ hz (by rw [dist_comm, hl]; exact hb),
    _, _, invariant A N h d, ⟨_, hx, he⟩, ⟨_, hy, rfl⟩⟩, hl⟩

def Least (r : ℝ) : Prop :=
  ∀ C D : W, Apart A N C D → ∀ x ∈ C.val, ∀ y ∈ D.val, r ≤ dist x y

include ha in
theorem minimum (C D : W) (h : Apart A N C D) (x y : ℍ) (hx : x ∈ C.val) (hy : y ∈ D.val) :
    ∃ E F : W, Apart A N E F ∧ ∃ u ∈ E.val, ∃ v ∈ F.val,
      0 < dist u v ∧ dist u v ≤ dist x y ∧ Least A N (dist u v) := by
  obtain ⟨p, hp, he⟩ := localize A N (dist x y) C D h x y hx hy le_rfl
  obtain ⟨q, hq, hm⟩ :=
    (compact A N _ (cutRepresentatives_compact Γ A) _).exists_isMinOn ⟨p,hp⟩
      (continuous_fst.dist continuous_snd).continuousOn
  have hl := (hm hp).trans_eq he
  obtain ⟨_, _, E, F, hEF, hE, hF⟩ := hq
  refine ⟨E, F, hEF, _, hE, _, hF, dist_pos.mpr ?_, hl, ?_⟩
  · intro hh
    have hn : E ≠ F := fun h => hEF 1 N.one_mem ((move_one A E).trans h)
    exact Set.disjoint_left.mp (native_lifted_walls_disjoint Γ A ha hn) hE (hh.symm ▸ hF)
  intro I J hij a ha b hb
  by_cases ht : dist a b ≤ dist x y
  · obtain ⟨r, hr, hdist⟩ := localize A N _ I J hij a b ha hb ht
    exact (hm hr).trans_eq hdist
  exact hl.trans (le_of_not_ge ht)

variable (a : ℝ → ℍ) (hA : Isometry a) (ℓ : ℝ) (hmin : Least A N ℓ)
    (C D : LiftedWall Γ A) (hCD : Apart A N C D) (hC : a 0 ∈ C.val) (hD : a ℓ ∈ D.val)

omit [N.Normal] in
include hA hmin hC hD hCD in
lemma avoids (t : ℝ) (ht : t ∈ Ioo 0 ℓ) : a t ∈ CutTree.cutOpen Γ A := by
  intro h
  change a t ∈ projection Γ ⁻¹' downstairsCut Γ A at h
  rw [preimage_downstairsCut_eq_liftedWalls] at h
  obtain ⟨E, hE⟩ := mem_iUnion.mp h
  rcases alternative A N hCD E with he | he
  · have hh := hmin _ _ he _ hC _ hE
    rw [hA.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht.1] at hh
    exact ht.2.not_ge hh
  have hh := hmin _ _ he _ hE _ hD
  rw [hA.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)] at hh
  linarith [ht.1]

include hA hmin hC hD hCD in
theorem distinct (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t < ℓ)
    (he : projection Γ (a s) = projection Γ (a t)) : False := by
  obtain ⟨d, hd⟩ := (projection_eq_iff Γ (a s) (a t)).mp he
  change (d : PSL2) • a s = a t at hd
  let z := (d : PSL2) • a 0
  let w := (d : PSL2) • a ℓ
  have hz : z ∈ ((M) d C).val := ⟨_, hC, rfl⟩
  have hw : w ∈ ((M) d D).val := ⟨_, hD, rfl⟩
  have hm (x : ℝ) : dist (a t) ((d : PSL2) • a x) = |s - x| := by
    rw [← hd]
    exact ((isometry_smul ℍ (d : PSL2)).dist_eq _ _).trans
      ((hA.dist_eq _ _).trans (Real.dist_eq _ _))
  have hz' : dist (a t) z = s := (hm 0).trans (by rw [sub_zero, abs_of_nonneg hs])
  have hw' : dist (a t) w = ℓ - s :=
    (hm ℓ).trans (by rw [abs_of_neg (sub_neg.mpr (hst.trans ht))]; ring)
  have hlt : dist (a t) (a ℓ) = ℓ - t := by
    rw [hA.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht)]; ring
  have h₀ : dist (a 0) (a t) = t := by
    rw [hA.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (hs.trans_lt hst)]
  have hn : ¬Apart A N ((M) d C) D := by
    intro h
    have h₁ := hmin _ _ h z hz _ hD
    have h₂ := dist_triangle z (a t) (a ℓ)
    rw [dist_comm z (a t), hz', hlt] at h₂
    linarith
  have hc := (alternative A N hCD ((M) d C)).resolve_right hn
  have hx := (alternative A N (invariant A N hCD d) D).resolve_left hn
  have hl := hmin _ _ hc _ hC z hz
  have hr := hmin _ _ hx _ hD w hw
  have hleft := dist_triangle (a 0) (a t) z
  have hright := dist_triangle (a ℓ) (a t) w
  rw [dist_comm (a ℓ) (a t), hlt, hw'] at hright
  have heq : dist (a 0) (a t) + dist (a t) z = dist (a 0) z := by linarith
  have hline := metric_extension_mem_line a hA 0 t (hs.trans_lt hst).ne z heq
  have hfree := avoids A N a hA ℓ hmin C D hCD hC hD t ⟨hs.trans_lt hst, ht⟩
  have hs' : 0 < s := hs.lt_of_ne fun e => by
    have ht' : a t ∈ ((M) d C).val := by rw [← hd, ← e]; exact hz
    apply hfree
    rw [preimage_downstairsCut_eq_liftedWalls]
    exact mem_iUnion.mpr ⟨_, ht'⟩
  let l := classicalLift (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
  let g := l.equivalence.symm d
  have he' (x : ℍ) : (g : SL(2,ℝ)) • x = (d : PSL2) • x := by
    rw [← CoherentLift.lift_action, l.equivalence.apply_symm_apply]
  have hp := smul_line_preserved_of_two_points a hA (g : SL(2,ℝ)) s hs'.ne'
    (by rw [he']; exact hline) (by rw [he', hd]; exact mem_range_self _)
  obtain ⟨u, hu⟩ := shift_of_line_preserved l.group a hA g hp
  have hu₀ : s + u = t := hA.injective ((hu s).symm.trans ((he' _).trans hd))
  have hez : z = a (t - s) := by
    refine (he' _).symm.trans ((hu 0).trans ?_)
    exact congrArg a (by linarith)
  rw [hez] at hz
  apply avoids A N a hA ℓ hmin C D hCD hC hD (t - s) ⟨by linarith, by linarith⟩
  rw [preimage_downstairsCut_eq_liftedWalls]
  exact mem_iUnion.mpr ⟨_, hz⟩

include hA hmin hC hD hCD in
theorem injective : InjOn (projection Γ ∘ a) (Ico 0 ℓ) := by
  intro s hs t ht he
  have hh := distinct A N a hA ℓ hmin C D hCD hC hD
  exact le_antisymm (le_of_not_gt fun h => hh t s ht.1 h hs.2 he.symm)
    (le_of_not_gt fun h => hh s t hs.1 h ht.2 he)

def Arc (b : ℝ) : Prop :=
  ∃ E F : W, Apart A N E F ∧ ∃ f : ℝ → ℍ, ∃ r : ℝ,
    Isometry f ∧ 0 < r ∧ r ≤ b ∧ f 0 ∈ E.val ∧ f r ∈ F.val ∧
    (∀ t ∈ Ioo 0 r, f t ∈ CutTree.cutOpen Γ A) ∧
    InjOn (projection Γ ∘ f) (Ico 0 r) ∧
    ∃ c : Vertex Γ A, CuspRun.Through c f 0 r ∧
      E.val ⊆ frontier (componentRegion Γ A c) ∧ F.val ⊆ frontier (componentRegion Γ A c)

include ha in
theorem of_pair (X Y : W) (h : Apart A N X Y) (x y : ℍ) (hx : x ∈ X.val) (hy : y ∈ Y.val) :
    Arc A N (dist x y) := by
  obtain ⟨E,F,he,u,hu,v,hv,hp,hl,hm⟩ := minimum A ha N X Y h x y hx hy
  obtain ⟨f,hf,h₀,h₁⟩ := exists_oriented_isometric_line u v (dist_pos.mp hp)
  let r := dist u v
  have hx' : f 0 ∈ E.val := h₀.symm ▸ hu
  have hy' : f r ∈ F.val := by rw [show r = dist u v from rfl, h₁]; exact hv
  have ha' := avoids A N f hf r hm E F he hx' hy'
  refine ⟨E, F, he, f, r, hf, hp, hl, hx', hy', ha', injective A N f hf r hm E F he hx' hy', ?_⟩
  have hOpen : f '' Ioo 0 r ⊆ CutTree.cutOpen Γ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ha' t ht
  obtain ⟨t, ht⟩ := exists_between hp
  have ht' : f t ∈ f '' Ioo 0 r := mem_image_of_mem _ ht
  let z : CutTree.CutPoint Γ A := ⟨f t, hOpen ht'⟩
  let c := ConnectedComponents.mk z
  have hSub : f '' Ioo 0 r ⊆ componentRegion Γ A c := by
    rw [componentRegion_eq_componentIn Γ A c z rfl]
    exact (isPreconnected_Ioo.image f hf.continuous.continuousOn).subset_connectedComponentIn
      ht' hOpen
  have hOff (w : ℍ) (D : W) (hw : w ∈ D.val) : w ∉ componentRegion Γ A c := by
    intro hc
    apply hc.1
    rw [preimage_downstairsCut_eq_liftedWalls]
    exact mem_iUnion.mpr ⟨D, hw⟩
  have hClose : f '' Icc 0 r ⊆ closure (componentRegion Γ A c) := by
    rw [← closure_Ioo (show (0:ℝ) < r from hp).ne]
    exact (image_closure_subset_closure_image hf.continuous).trans (closure_mono hSub)
  exact ⟨c, ⟨hp, hOff _ _ hx', hOff _ _ hy', fun t ht => hSub (mem_image_of_mem _ ht)⟩,
    TightTurn.on_frontier A ha E hx' (hClose (mem_image_of_mem _ (left_mem_Icc.mpr hp.le))),
    TightTurn.on_frontier A ha F hy' (hClose (mem_image_of_mem _ (right_mem_Icc.mpr hp.le)))⟩

end WP.V5.GenuineChildCut.TightShortArc
end
