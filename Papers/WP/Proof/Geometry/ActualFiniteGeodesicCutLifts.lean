import Papers.WP.Proof.Geometry.HyperbolicPrimitivePeriod
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.LocallyFinite

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial.PrimitiveRoots
variable (Δ : Subgroup SL(2, ℝ))

/-- The original full lift of the original chosen primitive representative. -/
def axisLift (c : Classes.Primitive Δ) (γ : Δ) : Set ℍ :=
  (fun z : ℍ => γ • z) '' range (Classes.representative Δ c).axis

/-- A set of distinct actual lines: redundant translating deck indices are not new lifts. -/
def liftLines (F : Finset (Classes.Primitive Δ)) : Set (Set ℍ) :=
  {L | ∃ c ∈ F, ∃ γ : Δ, L = axisLift Δ c γ}

/-- The literal cut subset of the original orbit surface. -/
def cutTrace (F : Finset (Classes.Primitive Δ)) : Set (OrbitSurface Δ) :=
  {p | ∃ c ∈ F, p ∈ Classes.trace Δ c}

/-- The original finite multicurve pulled back under the original projection. -/
def upstairsCut (F : Finset (Classes.Primitive Δ)) : Set ℍ :=
  OrbitSurface.projection Δ ⁻¹' cutTrace Δ F

lemma mem_axisLift (c : Classes.Primitive Δ) (γ : Δ) (x : ℍ) :
    x ∈ axisLift Δ c γ ↔ ∃ t : ℝ, γ • (Classes.representative Δ c).axis t = x := by
  simp only [axisLift, mem_image, mem_range, exists_exists_eq_and]

lemma projection_axisLift (c : Classes.Primitive Δ) (γ : Δ) :
    OrbitSurface.projection Δ '' axisLift Δ c γ = Classes.trace Δ c := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := (mem_axisLift Δ c γ x).mp hx
    rw [OrbitSurface.projection_smul]
    exact ⟨_, mem_range_self t, rfl⟩
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    exact ⟨γ • (Classes.representative Δ c).axis t,
      (mem_axisLift Δ c γ _).mpr ⟨t, rfl⟩, OrbitSurface.projection_smul Δ γ _⟩

lemma upstairsCut_eq_union (F : Finset (Classes.Primitive Δ)) :
    upstairsCut Δ F = ⋃ L ∈ liftLines Δ F, L := by
  ext x
  constructor
  · rintro ⟨c, hc, w, ⟨t, rfl⟩, he⟩
    obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Δ _ _).mp he
    exact mem_iUnion.mpr ⟨axisLift Δ c γ, mem_iUnion.mpr
      ⟨⟨c, hc, γ, rfl⟩, (mem_axisLift Δ c γ x).mpr ⟨t, hγ⟩⟩⟩
  · intro hx
    obtain ⟨L, hL⟩ := mem_iUnion.mp hx
    obtain ⟨hLF, hxL⟩ := mem_iUnion.mp hL
    obtain ⟨c, hc, γ, rfl⟩ := hLF
    refine ⟨c, hc, ?_⟩
    exact (projection_axisLift Δ c γ).subset ⟨x, hxL, rfl⟩

lemma upstairsCut_invariant (F : Finset (Classes.Primitive Δ)) (γ : Δ) (x : ℍ) :
    γ • x ∈ upstairsCut Δ F ↔ x ∈ upstairsCut Δ F := by
  change OrbitSurface.projection Δ (γ • x) ∈ cutTrace Δ F ↔
    OrbitSurface.projection Δ x ∈ cutTrace Δ F
  rw [OrbitSurface.projection_smul]

variable [IsCancelSMul Δ ℍ]

/-- Reducing an original unit-speed axis to its actual positive primitive period. -/
lemma axis_period_reduction (c : Classes.Primitive Δ) (t : ℝ) :
    ∃ (r : ℝ) (n : ℤ), r ∈ Ico 0 (Classes.length Δ c) ∧
      (Classes.representative Δ c).axis t =
        ((deckEquiv Δ).symm (Classes.representative Δ c).deck) ^ n •
          (Classes.representative Δ c).axis r := by
  let u := Classes.representative Δ c
  let g : Δ := (deckEquiv Δ).symm u.deck
  let r := toIcoMod u.period_pos 0 t
  let n := toIcoDiv u.period_pos 0 t
  have htrans (s : ℝ) : (g : SL(2, ℝ)) • u.axis s = u.axis (s + u.period) := by
    have h := u.translates s
    rw [show u.deck = deckEquiv Δ g from ((deckEquiv Δ).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at h
    exact h
  refine ⟨r, n, toIcoMod_mem_Ico' u.period_pos t, ?_⟩
  change u.axis t = (g : SL(2, ℝ)) ^ n • u.axis r
  rw [zpow_smul_axis _ _ _ htrans]
  congr 1
  simpa only [r, n, zsmul_eq_mul] using
    (toIcoMod_add_toIcoDiv_zsmul u.period_pos 0 t).symm

/-- Integral powers of the original period element preserve the whole genuine axis. -/
lemma axisLift_period_power (c : Classes.Primitive Δ) (γ : Δ) (n : ℤ) :
    axisLift Δ c (γ * ((deckEquiv Δ).symm (Classes.representative Δ c).deck) ^ n) =
      axisLift Δ c γ := by
  let u := Classes.representative Δ c
  let g : Δ := (deckEquiv Δ).symm u.deck
  have htrans (s : ℝ) : (g : SL(2, ℝ)) • u.axis s = u.axis (s + u.period) := by
    have h := u.translates s
    rw [show u.deck = deckEquiv Δ g from ((deckEquiv Δ).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at h
    exact h
  ext x
  simp only [mem_axisLift]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t + n * u.period, ?_⟩
    change (γ * g ^ n) • u.axis t = x at ht
    simp only [mul_smul, Subgroup.smul_def, Subgroup.coe_zpow] at ht
    rw [zpow_smul_axis _ _ _ htrans] at ht
    exact ht
  · rintro ⟨t, ht⟩
    refine ⟨t - n * u.period, ?_⟩
    change (γ * g ^ n) • u.axis (t - n * u.period) = x
    simp only [mul_smul, Subgroup.smul_def, Subgroup.coe_zpow]
    rw [zpow_smul_axis _ _ _ htrans, sub_add_cancel]
    exact ht

/-- The compact actual one-period segment, with both endpoints retained. -/
def fundamentalSegment (c : Classes.Primitive Δ) : Set ℍ :=
  (Classes.representative Δ c).axis '' Icc 0 (Classes.length Δ c)

omit [IsCancelSMul Δ ℍ] in
lemma fundamentalSegment_compact (c : Classes.Primitive Δ) :
    IsCompact (fundamentalSegment Δ c) :=
  isCompact_Icc.image (Classes.representative Δ c).isometry.continuous

/-- Every lift meeting K has a representative whose original compact period segment meets K. -/
lemma line_meets_compact_segment (c : Classes.Primitive Δ) (γ : Δ) (K : Set ℍ)
    (h : (axisLift Δ c γ ∩ K).Nonempty) :
    ∃ η : Δ, axisLift Δ c η = axisLift Δ c γ ∧
      ((fun z : ℍ => η • z) '' fundamentalSegment Δ c ∩ K).Nonempty := by
  obtain ⟨x, hx, hxK⟩ := h
  obtain ⟨t, ht⟩ := (mem_axisLift Δ c γ x).mp hx
  obtain ⟨r, n, hr, he⟩ := axis_period_reduction Δ c t
  let η := γ * ((deckEquiv Δ).symm (Classes.representative Δ c).deck) ^ n
  refine ⟨η, axisLift_period_power Δ c γ n, x, ?_, hxK⟩
  refine ⟨_, ⟨r, ⟨hr.1, hr.2.le⟩, rfl⟩, ?_⟩
  dsimp only [η]
  rw [mul_smul, ← he]
  exact ht

variable [DiscreteTopology Δ]

/-- Genuine local finiteness counts distinct lines, not infinitely many redundant deck indices. -/
theorem finite_lifts_meeting_compact (F : Finset (Classes.Primitive Δ))
    (K : Set ℍ) (hK : IsCompact K) :
    {L : Set ℍ | L ∈ liftLines Δ F ∧ (L ∩ K).Nonempty}.Finite := by
  classical
  let T (c : Classes.Primitive Δ) : Set Δ :=
    {γ | ((fun z : ℍ => γ • z) '' fundamentalSegment Δ c ∩ K).Nonempty}
  have hT (c : Classes.Primitive Δ) : (T c).Finite :=
    finite_disjoint_inter_image (fundamentalSegment_compact Δ c) hK
  have hfinite : (⋃ c ∈ F, axisLift Δ c '' T c).Finite :=
    F.finite_toSet.biUnion (fun c _ => (hT c).image (axisLift Δ c))
  apply hfinite.subset
  rintro L ⟨⟨c, hc, γ, rfl⟩, hmeet⟩
  obtain ⟨η, he, hη⟩ := line_meets_compact_segment Δ c γ K hmeet
  exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, ⟨η, hη, he⟩⟩⟩

omit [DiscreteTopology Δ] in
/-- Every original lift point has a true one-period representative on the same line. -/
lemma lift_point_period_reduction (c : Classes.Primitive Δ) (γ : Δ) (x : ℍ)
    (hx : x ∈ axisLift Δ c γ) :
    ∃ (η : Δ) (r : ℝ), r ∈ Ico 0 (Classes.length Δ c) ∧
      axisLift Δ c η = axisLift Δ c γ ∧ η • (Classes.representative Δ c).axis r = x := by
  obtain ⟨t, ht⟩ := (mem_axisLift Δ c γ x).mp hx
  obtain ⟨r, n, hr, he⟩ := axis_period_reduction Δ c t
  refine ⟨γ * ((deckEquiv Δ).symm (Classes.representative Δ c).deck) ^ n,
    r, hr, axisLift_period_power Δ c γ n, ?_⟩
  rw [mul_smul, ← he]
  exact ht

/-- Local finiteness is for the actual family of distinct full axis images. -/
theorem liftLines_locallyFinite (F : Finset (Classes.Primitive Δ)) :
    LocallyFinite (fun L : liftLines Δ F => (L : Set ℍ)) := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  have hf := finite_lifts_meeting_compact Δ F (closedBall x 1) (isCompact_closedBall x 1)
  have hp := hf.preimage (f := fun L : liftLines Δ F => (L : Set ℍ))
    Subtype.val_injective.injOn
  apply hp.subset
  rintro L ⟨p, hpL, hpx⟩
  exact ⟨L.property, p, hpL, mem_closedBall.mpr (mem_ball.mp hpx).le⟩

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
lemma axisLift_closed (c : Classes.Primitive Δ) (γ : Δ) :
    IsClosed (axisLift Δ c γ) := by
  have he : axisLift Δ c γ =
      range (fun t : ℝ => (γ : SL(2, ℝ)) • (Classes.representative Δ c).axis t) := by
    ext x
    simp only [mem_axisLift, mem_range, Subgroup.smul_def]
  rw [he]
  exact ((isometry_smul ℍ (γ : SL(2, ℝ))).comp
    (Classes.representative Δ c).isometry).isClosedEmbedding.isClosed_range

/-- The original full upstairs cut is closed, without a finite-area assumption. -/
theorem upstairsCut_closed (F : Finset (Classes.Primitive Δ)) :
    IsClosed (upstairsCut Δ F) := by
  rw [upstairsCut_eq_union]
  simpa only [iUnion_subtype] using
    (liftLines_locallyFinite Δ F).isClosed_iUnion
      (fun L => by obtain ⟨c, _, γ, he⟩ := L.property; rw [he]; exact axisLift_closed Δ c γ)

omit [DiscreteTopology Δ] in
/-- Simplicity of the original quotient curve forbids crossing distinct lifts of that curve. -/
theorem axisLift_eq_of_meet (c : Classes.Primitive Δ)
    (hs : Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) (γ δ : Δ)
    (h : (axisLift Δ c γ ∩ axisLift Δ c δ).Nonempty) :
    axisLift Δ c γ = axisLift Δ c δ := by
  obtain ⟨x, hxγ, hxδ⟩ := h
  obtain ⟨η, r, hr, heη, hxη⟩ := lift_point_period_reduction Δ c γ x hxγ
  obtain ⟨θ, s, hs', heθ, hxθ⟩ := lift_point_period_reduction Δ c δ x hxδ
  have hproj : OrbitSurface.projection Δ ((Classes.representative Δ c).axis r) =
      OrbitSurface.projection Δ ((Classes.representative Δ c).axis s) := by
    calc
      _ = OrbitSurface.projection Δ x := by
        simpa only [OrbitSurface.projection_smul] using congrArg (OrbitSurface.projection Δ) hxη
      _ = _ := by
        simpa only [OrbitSurface.projection_smul] using
          (congrArg (OrbitSurface.projection Δ) hxθ).symm
  have hrs : r = s := hs hr hs' hproj
  subst s
  have hηθ : η = θ := IsCancelSMul.right_cancel _ _
    ((Classes.representative Δ c).axis r) (hxη.trans hxθ.symm)
  exact heη.symm.trans ((congrArg (axisLift Δ c) hηθ).trans heθ)

omit [DiscreteTopology Δ] in
/-- The actual original simple disjoint finite multicurve has disjoint distinct lift lines. -/
theorem liftLines_pairwise_disjoint (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d)) :
    (liftLines Δ F).Pairwise Disjoint := by
  intro L hL M hM hLM
  apply Set.disjoint_left.mpr
  intro x hxL hxM
  obtain ⟨c, hc, γ, rfl⟩ := hL
  obtain ⟨d, hd', δ, rfl⟩ := hM
  by_cases hcd : c = d
  · subst d
    exact hLM (axisLift_eq_of_meet Δ c (hs c hc) γ δ ⟨x, hxL, hxM⟩)
  · apply Set.disjoint_left.mp (hd c hc d hd' hcd)
    · exact (projection_axisLift Δ c γ).subset ⟨x, hxL, rfl⟩
    · exact (projection_axisLift Δ d δ).subset ⟨x, hxM, rfl⟩

end WP.Geometry.HyperbolicModel.FiniteCut
