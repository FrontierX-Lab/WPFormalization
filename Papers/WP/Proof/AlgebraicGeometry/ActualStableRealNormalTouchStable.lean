import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTouch

/-! Incidence with any exit can be tested purely on marked words. -/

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

def Near (a b : Deck R.val) (y : BorderedWP.MarkedClass P L) :=
  ∃ d, labelled P d ∧ passing a d y ∧ ¬returns a d ∧ ¬apart (d * a * d⁻¹) b

theorem run_label (h : Runs o ho A (δ a)) : labelled P a := by
  obtain ⟨x,hx,he⟩ := run_translation h
  have hf := wall_labelled ρ l o ho A hx he rfl
  rwa [MulEquiv.symm_apply_apply] at hf

include F hL in
theorem touch_fixed (hA : Runs o ho A (δ a)) (hB : Runs o ho B (δ b))
    (y : BorderedWP.MarkedClass P L) :
    Touch hG o ho A B ↔ Near a b y := by
  have ha := run_label ρ l o ho hA
  constructor
  · rintro ⟨j,hj,g,hg,he⟩
    obtain ⟨d,rfl⟩ := (δ).surjective g
    have hd := run_label ρ l o ho hg
    exact ⟨d,hd,(active_fixed ρ l hL F o ho ha hd hA hg y).mp j.property,
      mt (incoming_iff ρ l hL o ho ha hA hg).mpr hj,fun hn =>
        (runs_apart ρ l o ho (runs_conj ρ l hL o ho ha hA d) hB).mpr hn he⟩
  rintro ⟨d,hd,hp,hn,he⟩
  obtain ⟨K,hK⟩ := runs_label ρ l hL o ho hd
  refine ⟨⟨K,(active_fixed ρ l hL F o ho ha hd hA hK y).mpr hp⟩,
    mt (incoming_iff ρ l hL o ho ha hA hK).mp hn, δ d,hK,?_⟩
  rwa [← runs_apart ρ l o ho (runs_conj ρ l hL o ho ha hA d) hB,not_not] at he

include hL in
theorem touch_pull {d : Deck R.val} (hd : move hG (δ d) A = A)
    (h : Touch hG o ho A (move hG (δ d) B)) : Touch hG o ho A B := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨j,hj,u,hu,he⟩ := h
  obtain ⟨c,rfl⟩ := (δ).surjective u
  have hh : move hG (δ d⁻¹) A = A := by
    rw [map_inv]
    simpa only [hd] using move_inv hG (δ d) A
  obtain ⟨i,hp⟩ := wall_period ρ l o ho A
  obtain ⟨k,hk⟩ := fix_shift hG o ho A hp _ hh
  refine ⟨carry hG o ho A hh hk j,fun h' => hj ((move_incoming hG A (δ d⁻¹) _).mp h'),
    _,runs_conj ρ l hL o ho (run_label ρ l o ho hu) hu d⁻¹,?_⟩
  rw [map_mul,map_mul,inv_inv,map_inv,move_mul,hd,move_mul,he,move_inv]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
