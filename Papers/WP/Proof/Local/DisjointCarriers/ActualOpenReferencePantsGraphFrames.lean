import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphFrames
import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenMarkedPeripheralFrame
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedInwardSewing

/-! The supplied original vertex markings carry continuous local inward frames
and exact sewing motions for every genuine named edge. -/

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

/-- A single open patch preserves inward orientations and literal signed
periods, and varies each physical sewing motion continuously. -/
theorem exists_actual_open_reference_pants_graph_frames
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (τ : X → Fin r → ℝ)
    (hτ : Continuous τ) (x₀ : X) :
    ∃ (V : Set X) (F : ∀ t : V, ReferencePantsGraphFrames D (x t.val) P (ρ t.val) (τ t.val))
      (σ : Fin r × Fin 2 → ℤ), IsOpen V ∧ x₀ ∈ V ∧
        (∀ e j, Continuous fun t => (F t).frame e j) ∧
        (∀ e, Continuous fun t => (F t).motion e) ∧
        (∀ t e j, (F t).sign e j = σ (e,j)) ∧
        ∀ (t : V) e j, a[t.val;e;j] ^ σ (e,j) =
          physicalAxisTranslation ((F t).frame e j) ((x t.val).val e) := by
  classical
  have hLocal (s : Fin r × Fin 2) :
      ∃ (U : Set X) (Q : X → SL(2, ℝ)) (ε : ℤ), IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn Q U ∧
        (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ U,
          axisSet a[t;s.1;s.2] = range (conjugateAxis (Q t)) ∧
          (∀ z ∈ coreDomain (ρ t (D.edgeVertex s)).val.hom.range, 0 ≤ ((Q t)⁻¹ • z).re) ∧
          a[t;s.1;s.2] ^ ε = physicalAxisTranslation (Q t) ((x t).val s.1) := by
    let c := D.edgeVertex s
    let i := prescribedCuffSlot D s.1 s.2
    have hL (t : X) : 0 < D.boundaryLengths (x t).val c i := by
      change 0 < D.boundaryLengths (x t).val (D.edgeVertex (s.1,s.2))
        (prescribedCuffSlot D s.1 s.2)
      rw [prescribedCuffSlot_length]
      exact (x t).property s.1
    obtain ⟨U,Q,ε,hU,hU₀,hQ,hε,h⟩ := actual_moving_marked_peripheral_inward_frame_on_open
      (B := P c) (fun t => D.boundaryLengths (x t).val c) (fun t => ρ t c) (hρ c) i hL x₀
    refine ⟨U,Q,ε,hU,hU₀,hQ,hε,fun t ht => ?_⟩
    obtain ⟨hAx,hIn,hPrim⟩ := h t ht
    refine ⟨hAx,hIn,?_⟩
    change _ = physicalAxisTranslation _ (D.boundaryLengths (x t).val
      (D.edgeVertex (s.1,s.2)) (prescribedCuffSlot D s.1 s.2)) at hPrim
    rwa [prescribedCuffSlot_length] at hPrim
  choose U Q σ hU hU₀ hQ hσ hGeom using hLocal
  let V := ⋂ s, U s
  have hV : IsOpen V := isOpen_iInter_of_finite hU
  have hV₀ : x₀ ∈ V := mem_iInter.mpr hU₀
  have hSub (s : Fin r × Fin 2) : V ⊆ U s := iInter_subset U s
  let frame (t : V) (e : Fin r) (j : Fin 2) := Q (e,j) t.val
  have hPrim (t : V) (e j) : a[t.val;e;j] ^ σ (e,j) =
      physicalAxisTranslation (frame t e j) ((x t.val).val e) :=
    (hGeom (e,j) t.val (hSub (e,j) t.property)).2.2
  let F (t : V) : ReferencePantsGraphFrames D (x t.val) P (ρ t.val) (τ t.val) :=
    { frame := frame t
      sign := fun e j => σ (e,j)
      motion := fun e => oppositeSewingMotion (frame t e 0) (frame t e 1) (τ t.val e)
      sign_valid := fun e j => hσ (e,j)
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
  have hMotion (e) : Continuous fun t : V => (F t).motion e :=
    continuous_opposite_sewing_motion (hF e 0) (hF e 1)
      ((continuous_apply e).comp (hτ.comp continuous_subtype_val))
  exact ⟨V,F,σ,hV,hV₀,hF,hMotion,fun _ _ _ => rfl,hPrim⟩

end WP.V5.Stage1.DisjointCarriers
