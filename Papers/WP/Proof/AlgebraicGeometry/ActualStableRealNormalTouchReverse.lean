import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMoveActive

/-! The exclusion of exits is symmetric in the two lifted ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

theorem incoming_first (u : l.group) : incoming hG (move hG u A) B ↔ incoming hG A B := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v*u,by rw [move_mul,hv]⟩
  rintro ⟨v,hv⟩
  exact ⟨v*u⁻¹,by rw [move_mul,move_inv,hv]⟩

include hL in
theorem touch_reverse (h : Touch hG o ho A B) : Touch hG o ho B A := by
  obtain ⟨j,hj,u,hu,rfl⟩ := h
  have he := (active_move ρ l hL o ho u).mpr j.property
  rw [run_fix ρ l o ho hu] at he
  exact ⟨⟨j.val,he⟩,mt (incoming_first ρ l u).mp hj,u⁻¹,runs_inv _ _ _ hu,move_inv hG u A⟩

include hL in
theorem touch_move (u : l.group) (h : Touch hG o ho A B) :
    Touch hG o ho (move hG u A) (move hG u B) := by
  obtain ⟨j,hj,v,hv,rfl⟩ := h
  obtain ⟨d,rfl⟩ := (δ).surjective u
  obtain ⟨c,rfl⟩ := (δ).surjective v
  have hk : ¬incoming hG (move hG (δ d) A) (move hG (δ d) j.val) := by
    rw [incoming_first,move_incoming]
    exact hj
  refine ⟨⟨_,(active_move ρ l hL o ho (δ d)).mpr j.property⟩,hk,_,
    runs_conj ρ l hL o ho (run_label ρ l o ho hv) hv d,?_⟩
  rw [map_mul,map_mul,map_inv,move_mul,move_inv,move_mul]

theorem switch_flip (a b : Deck R.val) :
    level a (b⁻¹ * a⁻¹) (BorderedWP.toMarkedClass ρ) = level a b (BorderedWP.toMarkedClass ρ) := by
  let m := classicalLift (Deck Γ) (Γ).property.2
  rw [level_lift ρ m,level_lift ρ m]
  have hh (X Y : SL(2, ℝ)) : turn X (Y⁻¹ * X⁻¹) = turn X Y := by
    rw [turn,turn,inv_mul_cancel_right,← mul_inv_rev,tau_inv,tau_inv,tau_swap Y X]
    ring
  simp only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,hh]

include hL in
theorem inner_reverse (h : Inner ρ l o ho (A := A) a b) :
    Inner ρ l o ho (A := A) a (b⁻¹ * a⁻¹) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨ha,hb,ht,hs⟩ := h
  have hr := run_fix ρ l o ho (runs_inv _ _ _ (negative_runs _ _ _ ha))
  obtain ⟨i,hx⟩ := wall_period ρ l o ho A
  obtain ⟨j,hy⟩ := wall_period ρ l o ho (move hG (δ b) A)
  have hz := reverse_active hG o ho A (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) hx hy (fun k => by
       obtain ⟨q,hq⟩ := wall_period ρ l o ho k; exact ⟨L q,hq⟩) hb
  refine ⟨ha,?_,?_,by rw [switch_flip]; exact hs⟩
  · have hh := (active_move ρ l hL o ho (δ b)⁻¹).mpr hz
    rw [move_inv] at hh
    rwa [map_mul,map_inv,map_inv,move_mul,hr]
  rw [map_mul,map_inv,map_inv,move_mul,hr]
  intro he
  have hh := touch_move ρ l hL o ho (δ b) (touch_reverse ρ l hL o ho he)
  have h' : move hG (δ b) (move hG (δ b)⁻¹ A) = A := by
    simpa only [inv_inv] using move_inv hG (δ b)⁻¹ A
  rw [h'] at hh
  exact ht hh

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
