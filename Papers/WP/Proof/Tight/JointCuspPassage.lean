import Papers.WP.Proof.Tight.JointCuspGuard
import Papers.WP.Proof.Tight.JointCuspHits
import Papers.WP.Proof.Tight.JointCuspRun

/-! Every intersection with a separating geodesic has a consecutive
geodesic subarc passing through either prescribed adjacent component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.GenuineChildCut.CuspPassage
open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.Representation
open WP.V5.BoundaryRelabelProposal CuspRun CuspHits CuspReturning CuspSecant

variable {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ)
local notation "B" => CuspGuard.singleton b.val
local notation "reg" => componentRegion Γ (B)
local notation "T" => a.val.period

lemma previous (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck)
    (s : ℝ) (hs : s ∈ times a b) :
    ∃ t ∈ times a b, t < s ∧ s ≤ t + (T) ∧ ∀ u ∈ Ioo t s, u ∉ times a b := by
  let F := times a b ∩ Ico (s - (T)) s
  have hf : F.Finite := (CuspHits.finite a b h (s - (T)) s).subset
    (fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.le⟩)
  have hn : F.Nonempty := ⟨s - (T), (CuspHits.periodic a b _).mp (by simpa using hs),
    le_rfl, sub_lt_self _ a.val.period_pos⟩
  obtain ⟨t, ⟨ht, hl, hr⟩, hm⟩ := Set.exists_max_image F id hf hn
  refine ⟨t, ht, hr, by linarith, fun u hu hu' => ?_⟩
  exact hu.1.not_ge (hm u ⟨hu', hl.trans hu.1.le, hu.2⟩)

def lift (d : Deck Γ) (s : ℝ) := (d : PSL2) • a.val.axis s

lemma iso (d : Deck Γ) : Isometry (lift a d) :=
  (isometry_smul ℍ (d : PSL2)).comp a.val.isometry

lemma region (d : Deck Γ) (s t : ℝ) (hs : s ∈ times a b) (ht : t ∈ times a b)
    (hst : s < t) (h : ∀ u ∈ Ioo s t, u ∉ times a b) :
    ∃ c : Vertex Γ (B), Through c (lift a d) s t := by
  let f := lift a d
  have hEq (u : ℝ) : f u ∈ CutTree.cutOpen Γ (B) ↔ u ∉ times a b := by
    change projection Γ (d • a.val.axis u) ∉ downstairsCut Γ (B) ↔ _
    rw [projection_smul Γ d]
    exact not_congr ⟨fun h' => (mem_iUnion.mp h').choose_spec,
      fun h' => mem_iUnion.mpr ⟨0, h'⟩⟩
  have hOpen : f '' Ioo s t ⊆ CutTree.cutOpen Γ (B) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hEq _).mpr (h _ hu)
  obtain ⟨u, hu⟩ := exists_between hst
  have hu' : f u ∈ f '' Ioo s t := mem_image_of_mem _ hu
  let z : CutTree.CutPoint Γ (B) := ⟨f u, hOpen hu'⟩
  let c := ConnectedComponents.mk z
  have hSub : f '' Ioo s t ⊆ (reg) c := by
    rw [componentRegion_eq_componentIn Γ (B) c z rfl]
    have hP : IsPreconnected (f '' Ioo s t) :=
      isPreconnected_Ioo.image f (iso a d).continuous.continuousOn
    exact hP.subset_connectedComponentIn hu' hOpen
  exact ⟨c, hst, fun hx => (hEq s).mp hx.1 hs, fun hx => (hEq t).mp hx.1 ht,
    fun u h' => hSub (mem_image_of_mem _ h')⟩

lemma ends (c : Vertex Γ (B)) (d : Deck Γ) (s t : ℝ) (h : Through c (lift a d) s t) :
    lift a d s ∈ closure ((reg) c) ∧ lift a d t ∈ closure ((reg) c) := by
  have h' : lift a d '' Icc s t ⊆ closure ((reg) c) := by
    rw [← closure_Ioo h.1.ne]
    refine (image_closure_subset_closure_image (iso a d).continuous).trans (closure_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact h.2.2.2 x hx
  exact ⟨h' (mem_image_of_mem _ (left_mem_Icc.mpr h.1.le)),
    h' (mem_image_of_mem _ (right_mem_Icc.mpr h.1.le))⟩

theorem select (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck)
    (c : Vertex Γ (B)) (hc : range b.val.axis ⊆ frontier ((reg) c))
    (d : Deck Γ) (s : ℝ) (hs : lift a d s ∈ range b.val.axis) :
    ∃ u v, (u = s ∨ v = s) ∧ Through c (lift a d) u v ∧
      v ≤ u + (T) ∧ u ∈ times a b ∧ v ∈ times a b ∧ ∀ t ∈ Ioo u v, t ∉ times a b := by
  have hs' : s ∈ times a b :=
    ⟨_, hs, projection_smul Γ d (a.val.axis s)⟩
  obtain ⟨x, hx, hxs, hxl, hX⟩ := previous a b h s hs'
  obtain ⟨y, hy, hsy, hyl, hY⟩ := subsequent a b h s hs'
  obtain ⟨p, hp⟩ := region a b d x s hx hs' hxs hX
  obtain ⟨q, hq⟩ := region a b d s y hs' hy hsy hY
  have hn : p ≠ q := by
    rintro rfl
    obtain ⟨r, hr⟩ := exists_between hxs
    obtain ⟨u, hu⟩ := exists_between hsy
    exact hp.2.2.1 (CuspRun.between _ _ (iso a d) r s u
      (hp.2.2.2 r hr) (hq.2.2.2 u hu) hr.2.le hu.1.le)
  obtain ⟨i, j, _, hg⟩ := sides b
  have hp' := hg p _ hs (ends a b p d x s hp).2
  have hq' := hg q _ hs (ends a b q d s y hq).1
  have hc' := hg c _ hs (frontier_subset_closure (hc hs))
  have he : c = p ∨ c = q := by grind
  rcases he with rfl | rfl
  · exact ⟨x, s, Or.inr rfl, hp, hxl, hx, hs', hX⟩
  exact ⟨s, y, Or.inl rfl, hq, hyl, hs', hy, hY⟩

lemma short (hN : Nontrivial (DownstairsVertex Γ (B)))
    (c : Vertex Γ (B)) (d : Deck Γ) (s t : ℝ) (h : Through c (lift a d) s t)
    (hh : lift a d s ∈ range b.val.axis ∨ lift a d t ∈ range b.val.axis)
    (hle : t ≤ s + (T)) : t < s + (T) := by
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  let g : Deck Γ := d * a.val.deck * d⁻¹
  have hmove (z : ℝ) : (g : PSL2) • lift a d z = lift a d (z + (T)) := by
    simp only [lift, g, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul,
      a.val.translates]
  obtain ⟨hs, ht⟩ := ends a b c d s _ h
  have hfix : componentAction Γ (B) g c = c := by
    rcases hh with hh | hh
    · have he : ((g⁻¹ : Deck Γ) : PSL2) • lift a d (s + (T)) ∈ range b.val.axis := by
        rw [← hmove, Subgroup.coe_inv, inv_smul_smul]
        exact hh
      have hu := returning b hN c g⁻¹ _ _ hh he hs ht
      change g⁻¹ • c = c at hu
      change g • c = c
      exact (congrArg (fun w : Vertex Γ (B) => g • w) hu).symm.trans (smul_inv_smul g c)
    exact returning b hN c g _ _ hh ((hmove s).symm ▸ hh) ht hs
  obtain ⟨u, hu⟩ := exists_between h.1
  have hU := h.2.2.2 u hu
  have hv : lift a d (u + (T)) ∈ (reg) c := by
    rw [← hmove, ← hfix, componentRegion_move]
    exact mem_image_of_mem _ hU
  apply h.2.2.1
  exact CuspRun.between _ _ (iso a d) u _ _ hU hv hu.2.le (by linarith [hu.1])

end WP.V5.GenuineChildCut.CuspPassage
end
