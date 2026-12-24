import Papers.WP.Proof.Geometry.ActualLoopCuffGeodesicTransversal
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes

/-! Align the true dual geodesic to the literal existing old PSL lift of
its cuff, retaining the exact other geodesics on the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CoreSL WP.V5.Local.MarkedReference
open WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FreeLoops FiniteCut.MarkedCut

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n g : ℕ} (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
  (hf : OrbitSurface.area l.group univ ≠ ⊤)

local notation "m" => pantsDimension g n
local notation "Δ" => l.group
local notation "Γ" => R.val
local notation "Q" => quotientHomeomorph Γ l
local notation "C" => actualReferencePantsCut R l P D
local notation "κ" => (C).classes
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "Dᵥ" => cutData Δ κ (C).injective (C).simple (C).disjoint hf β
local notation "π" => OrbitSurface.projection Δ

/-- The actual geodesic dual can be based at the fixed old original PSL
axis. The complete original primitive period is simple, the projected
intersection is unique, and every untouched cuff stays disjoint. -/
theorem exists_actual_based_psl_loop_cuff_dual (e : Fin m)
    (hLoop : (Dᵥ).edgeVertex (e, 0) = (Dᵥ).edgeVertex (e, 1)) :
    ∃ (b : PSLAxis Γ) (s t : ℝ),
      (D.axis e).axis s = b.axis t ∧
      InjOn (projection Γ ∘ b.axis) (Ico 0 b.period) ∧
      (curveTrace (D.axis e) ∩ curveTrace b).Subsingleton ∧
      ∀ j, j ≠ e → Disjoint (curveTrace b) (curveTrace (D.axis j)) := by
  obtain ⟨a, _, hInj, hOnce, hOther⟩ :=
    exists_native_loop_cuff_geodesic_transversal Δ κ (C).injective (C).simple (C).disjoint
      hf β e hLoop
  have hOld (j : Fin m) : Classes.trace Δ (κ j) = π '' range (D.axis j).axis := by
    rw [(C).class_eq j, Classes.trace_classOf]
    rfl
  have hOldLoop : (primitiveLoop Δ (Classes.representative Δ (κ e))).trace =
      π '' range (D.axis e).axis := (primitive_loop_trace_image Δ _).trans (hOld e)
  have hNewLoop : (primitiveLoop Δ a).trace = π '' range a.axis := primitive_loop_trace_image Δ a
  obtain ⟨p, hOne, _⟩ := hOnce
  rw [hOldLoop, hNewLoop] at hOne
  have hp : p ∈ (π '' range (D.axis e).axis) ∩ (π '' range a.axis) := hOne.symm ▸ mem_singleton p
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hp.1
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hp.2
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Δ _ _).mp (ht.trans hs.symm)
  let b := signedTranslatedPSLAxis (axisToPSL Γ l a) (l.equivalence δ) false
  have hbAxis (u : ℝ) : b.axis u = δ • a.axis u := lift_action (Deck Γ) l δ _
  have hbProj (u : ℝ) : Q (π (a.axis u)) = projection Γ (b.axis u) := by
    rw [hbAxis, ← quotientHomeomorph_projection Γ l, OrbitSurface.projection_smul]
  have hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period) := by
    intro u hu v hv he
    apply hInj hu hv
    apply (Q).injective
    change Q (π (a.axis u)) = Q (π (a.axis v))
    rw [hbProj, hbProj]
    exact he
  have hA (j : Fin m) : Q '' (π '' range (D.axis j).axis) = curveTrace (D.axis j) := by
    rw [image_image]
    rfl
  have hB : Q '' (π '' range a.axis) = curveTrace b := by
    ext w
    constructor
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
      exact mem_image_of_mem _ (mem_range_self u) |> (fun h => hbProj u ▸ h)
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨π (a.axis u), mem_image_of_mem _ (mem_range_self u), hbProj u⟩
  have hI : (curveTrace (D.axis e) ∩ curveTrace b).Subsingleton := by
    rw [← hA e, ← hB, ← image_inter (Q).injective, hOne, image_singleton]
    exact subsingleton_singleton
  refine ⟨b, s, t, (hbAxis t).trans hδ |>.symm, hb, hI, fun j hj => ?_⟩
  have hD := hOther j hj
  rw [hNewLoop, hOld j] at hD
  rw [← hB, ← hA j]
  exact hD.image (Q).injective.injOn subset_union_left subset_union_right

end WP.V5.BoundaryRelabelProposal
