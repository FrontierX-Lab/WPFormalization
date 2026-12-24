import Papers.WP.Proof.Geometry.ActualFiniteCutMixedCoreLift

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicMargulis

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- These are original primitive matrices whose actual closed displacement sublevel
meets the bounded working ball. Finiteness counts actual matrices, not presumed ends. -/
lemma finite_core_parabolics_meeting_ball (R : ℝ) :
    {γ : Δ | γ ∈ primitiveParabolics Δ ∧
      ({x : ℍ | dist x ((γ : SL(2, ℝ)) • x) ≤ 2 * finiteCutCoreDepth Δ F z hz} ∩
        closedBall z R).Nonempty}.Finite := by
  have hfin := (locallyFinite_deckDisplacementSublevels Δ
    (2 * finiteCutCoreDepth Δ F z hz)).finite_nonempty_inter_compact (isCompact_closedBall z R)
  exact hfin.subset (fun _ h => h.2)

/-- A finite actual list, constructed only after proving finiteness. -/
def finiteCutCoreParabolics (R : ℝ) : Finset Δ :=
  (finite_core_parabolics_meeting_ball Δ F z hz R).toFinset

lemma mem_finiteCutCoreParabolics (R : ℝ) (γ : Δ) :
    γ ∈ finiteCutCoreParabolics Δ F z hz R ↔ γ ∈ primitiveParabolics Δ ∧
      ({x : ℍ | dist x ((γ : SL(2, ℝ)) • x) ≤ 2 * finiteCutCoreDepth Δ F z hz} ∩
        closedBall z R).Nonempty := Set.Finite.mem_toFinset _

/-- Every true thin point in the working ball has a primitive mover in this exact
finite list, at that very original lift; the converse is the original definition. -/
theorem finiteCutCoreThin_at_ball (R : ℝ) (x : ℍ) (hx : x ∈ closedBall z R) :
    OrbitSurface.projection Δ x ∈ parabolicThinPart Δ (finiteCutCoreDepth Δ F z hz) ↔
      ∃ γ ∈ finiteCutCoreParabolics Δ F z hz R,
        x ∈ displacementRegion γ (finiteCutCoreDepth Δ F z hz) := by
  constructor
  · intro hp
    obtain ⟨γ, hγ, hxγ⟩ := exists_primitive_small_mover_at_lift Δ _ x hp
    refine ⟨γ, (mem_finiteCutCoreParabolics Δ F z hz R γ).mpr ⟨hγ, x, ?_, hx⟩, hxγ⟩
    exact le_of_lt (show dist x ((γ : SL(2, ℝ)) • x) <
      2 * finiteCutCoreDepth Δ F z hz from hxγ)
  · rintro ⟨γ, hγ, hxγ⟩
    have hprim := ((mem_finiteCutCoreParabolics Δ F z hz R γ).mp hγ).1
    exact ⟨x, rfl, γ, hprim.1, hprim.2.1, hxγ⟩

/-- Each actual listed matrix has its internally constructed genuine signed frame. -/
def finiteCutCoreCuspFrame (R : ℝ) (i : finiteCutCoreParabolics Δ F z hz R) : SL(2, ℝ) :=
  (exists_nonzero_parabolic_frame Δ i.val
    ((mem_finiteCutCoreParabolics Δ F z hz R i.val).mp i.property).1).choose

def finiteCutCoreCuspShift (R : ℝ) (i : finiteCutCoreParabolics Δ F z hz R) : ℝ :=
  (exists_nonzero_parabolic_frame Δ i.val
    ((mem_finiteCutCoreParabolics Δ F z hz R i.val).mp i.property).1).choose_spec.choose

lemma finiteCutCoreCuspShift_ne_zero (R : ℝ) (i : finiteCutCoreParabolics Δ F z hz R) :
    finiteCutCoreCuspShift Δ F z hz R i ≠ 0 :=
  (exists_nonzero_parabolic_frame Δ i.val
    ((mem_finiteCutCoreParabolics Δ F z hz R i.val).mp i.property).1).choose_spec.choose_spec.1

lemma finiteCutCoreCuspFrame_form (R : ℝ) (i : finiteCutCoreParabolics Δ F z hz R) :
    inFrame (finiteCutCoreCuspFrame Δ F z hz R i) i.val =
      unipotent (finiteCutCoreCuspShift Δ F z hz R i) ∨
    inFrame (finiteCutCoreCuspFrame Δ F z hz R i) i.val =
      -unipotent (finiteCutCoreCuspShift Δ F z hz R i) :=
  (exists_nonzero_parabolic_frame Δ i.val
    ((mem_finiteCutCoreParabolics Δ F z hz R i.val).mp i.property).1).choose_spec.choose_spec.2

/-- The listed actual parabolic region is precisely its signed-frame horoball,
with the unchanged original real height |q|/(2*sinh e). -/
lemma finiteCutCoreCuspRegion_height (R : ℝ) (i : finiteCutCoreParabolics Δ F z hz R) (x : ℍ) :
    x ∈ displacementRegion i.val (finiteCutCoreDepth Δ F z hz) ↔
      |finiteCutCoreCuspShift Δ F z hz R i| / (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) <
        ((finiteCutCoreCuspFrame Δ F z hz R i)⁻¹ • x).im := by
  let P := finiteCutCoreCuspFrame Δ F z hz R i
  let q := finiteCutCoreCuspShift Δ F z hz R i
  have hh := displacementRegion_inFrame P i.val (finiteCutCoreDepth Δ F z hz) (P⁻¹ • x)
  have hframe := signed_mem_horoball_iff _ q _ (finiteCutCoreCuspFrame_form Δ F z hz R i)
    (finiteCutCoreDepth_pos Δ F z hz) (P⁻¹ • x)
  simpa only [smul_inv_smul, horoball, mem_ofPred_eq] using hh.trans hframe.symm

/-- Exact finite actual horocycle-height inequalities for the whole bounded core restriction. -/
theorem finiteCutCore_at_ball_height_iff (R : ℝ) (x : ℍ) (hx : x ∈ closedBall z R) :
    OrbitSurface.projection Δ x ∈ deepParabolicTruncation Δ (finiteCutCoreDepth Δ F z hz) ↔
      ∀ i : finiteCutCoreParabolics Δ F z hz R,
        ((finiteCutCoreCuspFrame Δ F z hz R i)⁻¹ • x).im ≤
          |finiteCutCoreCuspShift Δ F z hz R i| /
            (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) := by
  change (¬ OrbitSurface.projection Δ x ∈ parabolicThinPart Δ _) ↔ _
  rw [finiteCutCoreThin_at_ball Δ F z hz R x hx]
  constructor
  · intro hn i
    apply le_of_not_gt
    intro hi
    exact hn ⟨i.val, i.property, (finiteCutCoreCuspRegion_height Δ F z hz R i x).mpr hi⟩
  · intro h ⟨γ, hγ, hxγ⟩
    exact not_lt_of_ge (h ⟨γ, hγ⟩)
      ((finiteCutCoreCuspRegion_height Δ F z hz R ⟨γ, hγ⟩ x).mp hxγ)

/-- Identity contributes no comparison or fake whole-plane bisector. -/
def finiteCutCoreMovers (R : ℝ) : Finset (pieceGroup Δ F z) :=
  (localMovers (pieceGroup Δ F z) z R).erase 1

omit [IsCancelSMul Δ ℍ] in
lemma mem_finiteCutCoreMovers (R : ℝ) (γ : pieceGroup Δ F z) :
    γ ∈ finiteCutCoreMovers Δ F z R ↔ γ ≠ 1 ∧ γ ∈ localMovers (pieceGroup Δ F z) z R :=
  Finset.mem_erase

omit [IsCancelSMul Δ ℍ] in
lemma finiteCutCoreMovers_comparisons (R : ℝ) (x : ℍ) :
    (∀ γ ∈ finiteCutCoreMovers Δ F z R, dist x z ≤ dist x (γ • z)) ↔
      ∀ γ ∈ localMovers (pieceGroup Δ F z) z R, dist x z ≤ dist x (γ • z) := by
  constructor
  · intro h γ hγ
    by_cases he : γ = 1
    · subst γ
      simp
    · exact h γ ((mem_finiteCutCoreMovers Δ F z R γ).mpr ⟨he, hγ⟩)
  · intro h γ hγ
    exact h γ ((mem_finiteCutCoreMovers Δ F z R γ).mp hγ).2

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
include hf hs hd

/-- Complete finite mixed inequalities on a genuine strict outer ball, using the original
physical domain, nonidentity seam comparisons and actual signed parabolic caps. -/
theorem finiteCutMixedCoreLift_mixed_inequalities :
    ∃ R : ℝ, 0 < R ∧ finiteCutMixedCoreLift Δ F z hz ⊆ ball z R ∧
      ∀ x ∈ closedBall z R,
        (x ∈ finiteCutMixedCoreLift Δ F z hz ↔ x ∈ pieceDomain Δ F z ∧
          (∀ γ ∈ finiteCutCoreMovers Δ F z R, dist x z ≤ dist x (γ • z)) ∧
          ∀ i : finiteCutCoreParabolics Δ F z hz R,
            ((finiteCutCoreCuspFrame Δ F z hz R i)⁻¹ • x).im ≤
              |finiteCutCoreCuspShift Δ F z hz R i| /
                (2 * Real.sinh (finiteCutCoreDepth Δ F z hz))) := by
  obtain ⟨R, hR, hball, he⟩ := finiteCutMixedCoreLift_finite_comparisons Δ F z hz hf hs hd
  refine ⟨R, hR, hball, ?_⟩
  intro x hx
  rw [he x hx, finiteCutCore_at_ball_height_iff Δ F z hz R x hx,
    ← finiteCutCoreMovers_comparisons]
  exact and_congr_right fun _ => and_comm

end WP.Geometry.HyperbolicModel.FiniteCut
