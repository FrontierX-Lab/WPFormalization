import Papers.WP.Proof.Local.CoreMarking.Geometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalSideNoncommute
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedFourHoledLengthFibre
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Raw
import Papers.WP.Proof.Local.SupportConjugation.Axes

/-! The physically available old-cuff twist varies the length of the
actual primitive two-crossing replacement by the regular real fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_translate)

variable {R : CofiniteSurfaceGroup} (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Δ" => l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ

private def physicalAxisOfNative (a : PrimitiveAxis (DeckGroup Δ) univ) : PSLAxis R.val where
  deck := l.equivalence ((deckEquiv Δ).symm a.deck)
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := (lift_action (Deck R.val) l _ _).trans (primitive_axis_translate Δ a t)
  primitive b m hm hb := by
    apply a.primitive (deckEquiv Δ (l.equivalence.symm b)) m hm
    have h := congrArg l.equivalence.symm hb
    rw [map_pow,l.equivalence.symm_apply_apply] at h
    rw [← map_pow,h,MulEquiv.apply_symm_apply]

/-- The exact physical twist length of a native replacement axis has
a continuous derivative and at most one critical point. The period word
and noncyclic factors come from its native lifted arcs. -/
theorem actual_replacement_physical_twist_length_fibre_regular
    {g n : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P₀ g) (i : Fin (pantsDimension g n))
    (u a : PrimitiveAxis (DeckGroup Δ) univ)
    (hWall : range u.axis = axisWall (D.axis i))
    (Y Z b₀ : Δ)
    (hWord : Y*Z = b₀*((deckEquiv Δ).symm a.deck)⁻¹*b₀⁻¹)
    (hY : l.equivalence Y ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hZ : l.equivalence Z ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hYnc : Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm u.deck))
    (hZnc : Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm u.deck))
    (rho : BorderedWP.MarkedRepresentation P₀ L)
    (tau : ℝ → BorderedWP.MarkedRepresentation P₀ L)
    (hTw : ∀ t, BorderedWP.PhysicalTwistRelation D i rho (tau t) t) :
    ∃ d : ℝ → ℝ,
      (∀ t, HasDerivAt (fun u : ℝ =>
        physicalLength ((tau u).val.hom (l.equivalence ((deckEquiv Δ).symm a.deck)))) (d t) t) ∧
      Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
  let A := physicalAxisOfNative l a
  let B := WP.V5.Local.SupportConjugation.conjugateAxis R.val (l.equivalence b₀)
    (physicalAxisOfNative l (WP.Geometry.ActualOrientedPrimitive.reverseAxis Δ a))
  have hB : B.deck = (l.equivalence b₀)*A.deck⁻¹*(l.equivalence b₀)⁻¹ := by
    change (l.equivalence b₀)*l.equivalence ((deckEquiv Δ).symm a.deck⁻¹)*(l.equivalence b₀)⁻¹ = _
    rw [map_inv,map_inv]
    rfl
  have hProd : l.equivalence Y*l.equivalence Z = B.deck := by
    rw [← map_mul,hWord,hB]
    simp only [map_mul,map_inv,A,physicalAxisOfNative]
  have hYn := original_physical_axis_not_commute_of_native_noncuff_power R.val l
    (D.axis i) (D.sides i) u hWall Y hYnc
  have hZn := original_physical_axis_not_commute_of_native_noncuff_power R.val l
    (D.axis i) (D.sides i) u hWall Z hZnc
  obtain ⟨P,hP⟩ : ∃ P : SL(2, ℝ), NormalizesImageAxis rho.val (D.axis i).deck P := by
    obtain ⟨P,h | h⟩ := hTw 0
    · exact ⟨P,h.2.1⟩
    · obtain ⟨S,_,h⟩ := h
      exact ⟨P,h.1⟩
  obtain ⟨d,hd,hD,hCrit⟩ := actual_bordered_twice_crossing_length_fibre_regular D i rho tau l P hP hTw
    B (l.equivalence Y) (l.equivalence Z) hProd hY hZ hYn hZn
  have hLength :
      (fun u : ℝ => physicalLength ((tau u).val.hom B.deck)) =
        fun u : ℝ => physicalLength ((tau u).val.hom (l.equivalence ((deckEquiv Δ).symm a.deck))) := by
    funext t
    simp only [hB,map_mul,map_inv,WP.V5.Local.CoreMarking.physicalLength_conjugate,
      WP.V5.Local.CoreMarking.physicalLength_inv,A,physicalAxisOfNative]
  exact ⟨d,fun t => hLength ▸ hd t,hD,hCrit⟩

#print axioms actual_replacement_physical_twist_length_fibre_regular

end WP.V5.BoundaryRelabelProposal
