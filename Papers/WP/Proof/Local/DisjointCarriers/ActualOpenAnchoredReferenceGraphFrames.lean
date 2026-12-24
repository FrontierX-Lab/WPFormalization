import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenAnchoredPeripheralFrame
import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenReferencePantsGraphFrames

/-! The original signed frame and physical sewing gauge can be fixed at
any genuine starting tuple of the moving reference graph. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier
open WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame WP.Geometry.HyperbolicModel.Axial

variable {n r : ℕ} {D : MulticurveCutData n r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths (x t).val c)}

local notation "a[" t ";" e ";" j "]" => prescribedReferenceCuffDeck D (x t) P (ρ t) e j

/-- A single open neighborhood continues the given original inward
frames and exact physical sewing matrices in their fixed base gauge. -/
theorem exists_actual_open_reference_pants_graph_frames_through
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (τ : X → Fin r → ℝ)
    (hτ : Continuous τ) (s : X)
    (F₀ : ReferencePantsGraphFrames D (x s) P (ρ s) (τ s))
    (hPrim₀ : ∀ e j, a[s;e;j] ^ F₀.sign e j =
      physicalAxisTranslation (F₀.frame e j) ((x s).val e))
    (hMotion₀ : ∀ e, F₀.motion e = oppositeSewingMotion (F₀.frame e 0) (F₀.frame e 1) (τ s e)) :
    ∃ (V : Set X) (hs : s ∈ V) (F : ∀ t : V,
        ReferencePantsGraphFrames D (x t.val) P (ρ t.val) (τ t.val)),
      IsOpen V ∧ (∀ e j, Continuous fun t => (F t).frame e j) ∧
        (∀ e, Continuous fun t => (F t).motion e) ∧
        (∀ e j, (F ⟨s,hs⟩).frame e j = F₀.frame e j) ∧
        (∀ e, (F ⟨s,hs⟩).motion e = F₀.motion e) ∧
        (∀ t e j, (F t).sign e j = F₀.sign e j) ∧
        ∀ (t : V) e j, a[t.val;e;j] ^ F₀.sign e j =
          physicalAxisTranslation ((F t).frame e j) ((x t.val).val e) := by
  classical
  have hLocal (b : Fin r × Fin 2) :
      ∃ (U : Set X) (Q : X → SL(2, ℝ)), IsOpen U ∧ s ∈ U ∧ ContinuousOn Q U ∧
        Q s = F₀.frame b.1 b.2 ∧ ∀ t ∈ U,
          axisSet a[t;b.1;b.2] = range (conjugateAxis (Q t)) ∧
          (∀ z ∈ coreDomain (ρ t (D.edgeVertex b)).val.hom.range, 0 ≤ ((Q t)⁻¹ • z).re) ∧
          a[t;b.1;b.2] ^ F₀.sign b.1 b.2 = physicalAxisTranslation (Q t) ((x t).val b.1) := by
    let c := D.edgeVertex b
    let i := prescribedCuffSlot D b.1 b.2
    have hL (t : X) : 0 < D.boundaryLengths (x t).val c i := by
      change 0 < D.boundaryLengths (x t).val (D.edgeVertex (b.1,b.2))
        (prescribedCuffSlot D b.1 b.2)
      rw [prescribedCuffSlot_length]
      exact (x t).property b.1
    have hBase : a[s;b.1;b.2] ^ F₀.sign b.1 b.2 =
        physicalAxisTranslation (F₀.frame b.1 b.2) (D.boundaryLengths (x s).val c i) := by
      change _ = physicalAxisTranslation _ (D.boundaryLengths (x s).val
        (D.edgeVertex (b.1,b.2)) (prescribedCuffSlot D b.1 b.2))
      rw [prescribedCuffSlot_length]
      exact hPrim₀ b.1 b.2
    obtain ⟨U,Q,hU,hUs,hQ,hAt,h⟩ := actual_moving_marked_peripheral_inward_frame_on_open_through
      (B := P c) (fun t => D.boundaryLengths (x t).val c) (fun t => ρ t c) (hρ c) i hL s
      (F₀.frame b.1 b.2) (F₀.sign b.1 b.2) (F₀.sign_valid b.1 b.2) hBase (F₀.inward b.1 b.2)
    refine ⟨U,Q,hU,hUs,hQ,hAt,fun t ht => ?_⟩
    obtain ⟨hAx,hIn,hP⟩ := h t ht
    refine ⟨hAx,hIn,?_⟩
    change _ = physicalAxisTranslation _ (D.boundaryLengths (x t).val
      (D.edgeVertex (b.1,b.2)) (prescribedCuffSlot D b.1 b.2)) at hP
    rwa [prescribedCuffSlot_length] at hP
  choose U Q hU hUs hQ hAt hGeom using hLocal
  let V := ⋂ b, U b
  have hV : IsOpen V := isOpen_iInter_of_finite hU
  have hs : s ∈ V := mem_iInter.mpr hUs
  have hSub (b : Fin r × Fin 2) : V ⊆ U b := iInter_subset U b
  let frame (t : V) (e : Fin r) (j : Fin 2) := Q (e,j) t.val
  have hPrim (t : V) (e j) : a[t.val;e;j] ^ F₀.sign e j =
      physicalAxisTranslation (frame t e j) ((x t.val).val e) :=
    (hGeom (e,j) t.val (hSub (e,j) t.property)).2.2
  let F (t : V) : ReferencePantsGraphFrames D (x t.val) P (ρ t.val) (τ t.val) :=
    { frame := frame t
      sign := F₀.sign
      motion := fun e => oppositeSewingMotion (frame t e 0) (frame t e 1) (τ t.val e)
      sign_valid := F₀.sign_valid
      axis_exact := fun e j => (hGeom (e,j) t.val (hSub (e,j) t.property)).1
      inward := fun e j => (hGeom (e,j) t.val (hSub (e,j) t.property)).2.1
      twist := fun e => (actual_sew_in_frames_explicit (frame t e 0) (frame t e 1)
        ((x t.val).val e) (τ t.val e)).1
      period := fun e k => by
        rw [hPrim,hPrim]
        exact (actual_sew_in_frames_explicit (frame t e 0) (frame t e 1)
          ((x t.val).val e) (τ t.val e)).2.2.2 k
      negative_crossing := fun e => (actual_sew_in_frames_explicit (frame t e 0) (frame t e 1)
        ((x t.val).val e) (τ t.val e)).2.2.1
      positive_crossing := fun e => (actual_sew_in_frames_explicit (frame t e 0) (frame t e 1)
        ((x t.val).val e) (τ t.val e)).2.1 }
  have hF (e j) : Continuous fun t : V => (F t).frame e j :=
    continuousOn_iff_continuous_domRestrict.mp ((hQ (e,j)).mono (hSub (e,j)))
  have hMotion (e : Fin r) : Continuous fun t : V => (F t).motion e :=
    continuous_opposite_sewing_motion (hF e 0) (hF e 1)
      ((continuous_apply e).comp (hτ.comp continuous_subtype_val))
  refine ⟨V,hs,F,hV,hF,hMotion,fun e j => hAt (e,j),fun e => ?_,fun _ _ _ => rfl,hPrim⟩
  change oppositeSewingMotion (Q (e,0) s) (Q (e,1) s) (τ s e) = F₀.motion e
  rw [hAt,hAt,hMotion₀]

omit [TopologicalSpace X] in
/-- The physical frame, sign and motion determine the complete original
sewing data at the base; the remaining fields are its verified proofs. -/
theorem referencePantsGraphFrames_eq_of_frame_sign_motion {τ : Fin r → ℝ} {x₀ : X}
    (F G : ReferencePantsGraphFrames D (x x₀) P (ρ x₀) τ)
    (hFrame : F.frame = G.frame) (hSign : F.sign = G.sign) (hMotion : F.motion = G.motion) :
    F = G := by
  cases F
  cases G
  congr

/-- The continuous local sewing agrees exactly with the given base
sewing, including the original normalizations used to place the deck. -/
theorem exists_actual_open_reference_pants_graph_frames_exact_base
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (τ : X → Fin r → ℝ)
    (hτ : Continuous τ) (s : X) (F₀ : ReferencePantsGraphFrames D (x s) P (ρ s) (τ s))
    (hPrim₀ : ∀ e j, a[s;e;j] ^ F₀.sign e j =
      physicalAxisTranslation (F₀.frame e j) ((x s).val e))
    (hMotion₀ : ∀ e, F₀.motion e = oppositeSewingMotion (F₀.frame e 0) (F₀.frame e 1) (τ s e)) :
    ∃ (V : Set X) (hs : s ∈ V) (F : ∀ t : V,
        ReferencePantsGraphFrames D (x t.val) P (ρ t.val) (τ t.val)),
      IsOpen V ∧ (∀ e j, Continuous fun t => (F t).frame e j) ∧
        (∀ e, Continuous fun t => (F t).motion e) ∧ F ⟨s,hs⟩ = F₀ ∧
        (∀ t e j, (F t).sign e j = F₀.sign e j) ∧
        ∀ (t : V) e j, a[t.val;e;j] ^ F₀.sign e j =
          physicalAxisTranslation ((F t).frame e j) ((x t.val).val e) := by
  obtain ⟨V,hs,F,hV,hFrame,hMotion,hF,hM,hSign,hPrim⟩ :=
    exists_actual_open_reference_pants_graph_frames_through hρ τ hτ s F₀ hPrim₀ hMotion₀
  refine ⟨V,hs,F,hV,hFrame,hMotion,?_,hSign,hPrim⟩
  exact referencePantsGraphFrames_eq_of_frame_sign_motion _ _
    (funext fun e => funext (hF e)) (funext fun e => funext (hSign ⟨s,hs⟩ e)) (funext hM)

end WP.V5.Stage1.DisjointCarriers
