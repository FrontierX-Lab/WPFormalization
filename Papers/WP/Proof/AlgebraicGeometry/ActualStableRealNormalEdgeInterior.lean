import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalNoSecond
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendInterior
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalObstruction

/-! An exterior return yields an actual nonperipheral simple waist. -/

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

open BasedPair
namespace MarkedGaps
variable {ρ l hL i} (D : MarkedGaps ρ l hL i)
local notation "W" => cuffWall ρ i (hL i)
local notation "V" => Label (Deck R.val)


open OrderTrace


open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed.Trinion.Walk
open WP.External.ShortLoopStraighteningGeometry

set_option maxHeartbeats 980000 in
-- The periods, endpoints and inverse moves all refer to the same marked core.
theorem edge_interior {g : ℕ} {A : ReferencePants R P g} (F : ClassicalFNCoordinates A L)
    (hd : 0 < pantsDimension g n) (e : D.Edge) :
    ∃ a b : Deck R.val, BasedPair.label a b = D.edgeCode e ∧
      Nonempty (Loop l.group (δ (b * a))) ∧ b * a ≠ 1 ∧ ¬ labelled P (b * a) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hx := actual_period ρ l D.base D.interior i (hL i)
  have hy := D.label_period e.val.val.val
  have hs := D.scheme.signed e
  have hp := D.scheme.signs e
  have hM := D.scheme.external e
  have hc := coreDomain_closed (Deck Γ)
  have hv := coreDomain_convex (Deck Γ)
  have hb := actual_boundary ρ
  obtain ⟨u, _, hu⟩ := shift_fix hG D.base D.interior W hx (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hu
  obtain ⟨v, _, hg, hq⟩ := frame_period hG D.base D.interior W hs hy
  let a := (δ).symm u
  let b := (δ).symm v
  have ha : same (matrix D.base D.interior W (δ a)) (diagonal (-(L i))) := by
    rw [show δ a = u from (δ).apply_symm_apply _]
    exact hu
  have hm : same (matrix D.base D.interior W (δ b))
      (peripheral (D.scheme.P e) (L (D.destination e))) := by
    rw [show δ b = v from (δ).apply_symm_apply _]
    exact hg
  have hq' : Negative D.base D.interior e.val.val.val (δ b) := by
    rw [show δ b = v from (δ).apply_symm_apply _]
    exact ⟨_,hy,hq⟩
  obtain ⟨r,_,⟨d,hd',hd''⟩,hr⟩ := right_active hG D.base D.interior W hc hv hb hx e.val.val
    e.property hy hs hp
  have he : active (event hG D.base D.interior W) (move hG (δ b) W) := by
    rw [element_of_same D.base D.interior W (hm.trans hd''.symm),hd']
    exact r.property
  refine ⟨a,b,(D.edgeCode_eq e ⟨_,hx,ha⟩ hq').symm,?_,?_⟩
  · rw [map_mul]
    obtain ⟨_,w,_⟩ := balanced_return hG D.base D.interior W hc hv hb hx ha hm hM he
    exact ⟨w⟩
  have ht : active (event hG D.base D.interior W) (move hG (δ (b * a)) W) := by
    have hz : Runs D.base D.interior W (δ a) := ⟨_,hx,Or.inr ha⟩
    rwa [map_mul,move_mul,run_fix ρ l D.base D.interior hz]
  have hn := awake.ne hG D.base D.interior W ⟨_,ht⟩
  constructor
  · intro h
    apply hn
    change W = move hG (δ (b * a)) W
    rw [h, map_one]
    apply Subtype.ext
    change _ = (fun z : ℍ => (1 : SL(2,ℝ)) • z) '' _
    simp
  intro hl
  obtain ⟨k,hk⟩ := runs_label ρ l hL D.base D.interior hl
  have hne : W ≠ k := by
    intro h'
    rw [← h'] at hk
    exact hn (run_fix ρ l D.base D.interior hk).symm
  have hN := actual_nonpants ρ l F hL hd D.base D.interior W hx
  have hj := (only_shadow hG D.base D.interior W hc hv hb e.val.val e.property).trans
    (link_shadow D.base D.interior W hs hp hy.1)
  apply no_second hG D.base D.interior W hc hv hb hx hN (j := e.val.val) (r := r)
    e.property hy ⟨_,_,_,hj,hr⟩ hM hr _ _ hne (runs_inv _ _ _ hk)
  · rw [← matrix_inv,map_mul,matrix_mul]
    exact (hm.mul ha).backed
  obtain ⟨_,hy'⟩ := wall_period ρ l D.base D.interior (move hG (δ (b * a)) W)
  have hz := reverse_active hG D.base D.interior W hc hv hb hx hy' (fun j => by
    obtain ⟨q,h⟩ := wall_period ρ l D.base D.interior j
    exact ⟨L q,h⟩) ht
  have hh := (active_move ρ l hL D.base D.interior (δ (b * a))⁻¹).mpr hz
  rwa [move_inv] at hh

end MarkedGaps
end WP.Geometry.HyperbolicGaps.Normal
