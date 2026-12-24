import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenMarkedPeripheralFrame
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedInwardSewing

/-! All original named cuff frames and exact geometric sewing motions are
continuous on a single parameter neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X]
  {x : X → PositiveLengths r}
  {ρ : ∀ t c, PieceRepresentation W₀ D st (x t).val c}

local notation "a[" t ";" e ";" j "]" => prescribedCuffDeck W₀ D st (x t) (ρ t) e j

/-- Restrict to one common open neighborhood so that every original half-side
has its exact inward frame and a fixed signed primitive word. -/
theorem exists_actual_open_prescribed_inward_frames
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (x₀ : X) :
    ∃ (V : Set X) (F : ∀ t : V, PrescribedInwardFrames (ρ := ρ t.val))
      (σ : Fin r × Fin 2 → ℤ), IsOpen V ∧ x₀ ∈ V ∧
        (∀ e j, Continuous fun t => (F t).frame e j) ∧
        ∀ t e j, (F t).sign e j = σ (e,j) := by
  classical
  have hLocal (s : Fin r × Fin 2) :
      ∃ (U : Set X) (P : X → SL(2, ℝ)) (ε : ℤ), IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn P U ∧
        (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ U,
          axisSet a[t;s.1;s.2] = range (conjugateAxis (P t)) ∧
          (∀ z ∈ coreDomain (ρ t (D.edgeVertex s)).val.hom.range, 0 ≤ ((P t)⁻¹ • z).re) ∧
          a[t;s.1;s.2] ^ ε = physicalAxisTranslation (P t) ((x t).val s.1) := by
    let c := D.edgeVertex s
    let i := prescribedCuffSlot D s.1 s.2
    have hL (t : X) : 0 < D.boundaryLengths (x t).val c i := by
      change 0 < D.boundaryLengths (x t).val (D.edgeVertex (s.1,s.2))
        (prescribedCuffSlot D s.1 s.2)
      rw [prescribedCuffSlot_length]
      exact (x t).property s.1
    obtain ⟨U, P, ε, hU, hU₀, hP, hε, h⟩ :=
      actual_moving_marked_peripheral_inward_frame_on_open
        (B := pieceReference W₀ D st c) (fun t => D.boundaryLengths (x t).val c)
        (fun t => ρ t c) (hρ c) i hL x₀
    refine ⟨U, P, ε, hU, hU₀, hP, hε, fun t ht => ?_⟩
    obtain ⟨hAx, hIn, hPrim⟩ := h t ht
    refine ⟨hAx, hIn, ?_⟩
    change _ = physicalAxisTranslation _ (D.boundaryLengths (x t).val
      (D.edgeVertex (s.1,s.2)) (prescribedCuffSlot D s.1 s.2)) at hPrim
    rwa [prescribedCuffSlot_length] at hPrim
  choose U P σ hU hU₀ hP hσ hGeom using hLocal
  let V := ⋂ s, U s
  have hV : IsOpen V := isOpen_iInter_of_finite hU
  have hV₀ : x₀ ∈ V := mem_iInter.mpr hU₀
  have hSub (s : Fin r × Fin 2) : V ⊆ U s := iInter_subset U s
  let F (t : V) : PrescribedInwardFrames (ρ := ρ t.val) :=
    { frame := fun e j => P (e,j) t.val
      sign := fun e j => σ (e,j)
      sign_valid := fun e j => hσ (e,j)
      axis_exact := fun e j => (hGeom (e,j) t.val (hSub (e,j) t.property)).1
      inward := fun e j => (hGeom (e,j) t.val (hSub (e,j) t.property)).2.1
      primitive := fun e j => (hGeom (e,j) t.val (hSub (e,j) t.property)).2.2 }
  exact ⟨V, F, σ, hV, hV₀, fun e j =>
    continuousOn_iff_continuous_domRestrict.mp ((hP (e,j)).mono (hSub (e,j))),
    fun _ _ _ => rfl⟩

/-- The finite actual frame neighborhood supplies the jointly continuous
physical sewing motions at any given continuous family of phases. -/
theorem exists_actual_open_prescribed_sewing_motions
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (τ : X → Fin r → ℝ)
    (hτ : Continuous τ) (x₀ : X) :
    ∃ (V : Set X) (F : ∀ t : V, PrescribedGraphFrames W₀ D st (x t.val) (ρ t.val) (τ t.val))
      (σ : Fin r × Fin 2 → ℤ), IsOpen V ∧ x₀ ∈ V ∧
        (∀ e, Continuous fun t => (F t).motion e) ∧ ∀ t e j, (F t).sign e j = σ (e,j) := by
  obtain ⟨V, F, σ, hV, hV₀, hF, hσ⟩ := exists_actual_open_prescribed_inward_frames hρ x₀
  let M (t : V) : PrescribedGraphFrames W₀ D st (x t.val) (ρ t.val) (τ t.val) :=
    (F t).graphAtPhase
  refine ⟨V, M, σ, hV, hV₀, fun e => ?_, hσ⟩
  exact continuous_opposite_sewing_motion (hF e 0) (hF e 1)
    ((continuous_apply e).comp (hτ.comp continuous_subtype_val))

/-- The jointly continuous sewing motions keep the original signed primitive
translation in the literal physical arclength frame at every parameter. -/
theorem exists_actual_open_prescribed_sewing_motions_with_primitives
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (τ : X → Fin r → ℝ)
    (hτ : Continuous τ) (x₀ : X) :
    ∃ (V : Set X) (F : ∀ t : V, PrescribedGraphFrames W₀ D st (x t.val) (ρ t.val) (τ t.val))
      (σ : Fin r × Fin 2 → ℤ), IsOpen V ∧ x₀ ∈ V ∧
        (∀ e, Continuous fun t => (F t).motion e) ∧
        (∀ t e j, (F t).sign e j = σ (e,j)) ∧
        ∀ (t : V) e j, a[t.val;e;j] ^ σ (e,j) =
          physicalAxisTranslation ((F t).frame e j) ((x t.val).val e) := by
  obtain ⟨V,F,σ,hV,hV₀,hF,hσ⟩ := exists_actual_open_prescribed_inward_frames hρ x₀
  let M (t : V) : PrescribedGraphFrames W₀ D st (x t.val) (ρ t.val) (τ t.val) :=
    (F t).graphAtPhase
  refine ⟨V,M,σ,hV,hV₀,?_,hσ,?_⟩
  · intro e
    exact continuous_opposite_sewing_motion (hF e 0) (hF e 1)
      ((continuous_apply e).comp (hτ.comp continuous_subtype_val))
  · intro t e j
    rw [← hσ t e j]
    exact (F t).primitive e j

end WP.V5.Stage1.DisjointCarriers
