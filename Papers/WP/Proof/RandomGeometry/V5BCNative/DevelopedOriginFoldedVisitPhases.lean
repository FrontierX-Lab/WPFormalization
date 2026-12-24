import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicVisitPhases
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedPhaseShift

/-! The literal folded endpoint phase matches both true directed
intervals of its original edge in the same development. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The original ideal phase of a true folded leaf lies between the
two marked cubic endpoint phases of its two occupied visits. This
also applies to the root fold with phase zero. -/
theorem actual_finite_folded_marked_visit_corner_phases_with_endpoints (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (t.val.1.numLeaves+1)) (w : Vertex (.inl t.val)) (k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) (R.leafLabels i).val 0 w k ∨
      AdjacentSides (.inl t.val) w k (R.leafLabels i).val 0)
    (ab : ℝ × ℝ) (hw : vertexAngles (.inl t.val) w = some ab)
    (d γ : R.cusps.lift.group) (a : ℝ) (aw : Fin 3 → ℝ)
    (hAw : ∀ j, aw j ∈ Ico (0:ℝ) 1) :
    let v := (R.leafLabels i).val
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    let frame (δ : R.cusps.lift.group) := (finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ))
    let ideal (δ : R.cusps.lift.group) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (G 2)
    let phase (δ : R.cusps.lift.group) := (ideal δ).re/(1-(ideal δ).im)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame γ)) (G 0) = Complex.I →
    a = Int.fract (phase γ) →
    (∀ j, ∃ (δ : R.cusps.lift.group) (y : ℍ),
      finiteOriginKleinDualCenter t R (w,d) = klein y ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (H j) = Complex.I ∧
      aw j = (frame δ • y).re) →
    ∃ (δ ε : R.cusps.lift.group) (y : ℍ),
      let S := frame δ
      let T := frame ε
      let r := phase δ
      finiteOriginKleinDualCenter t R (w,d) = klein y ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 2) = ideal δ ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 0) = Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 1) = Complex.I ∧
      (S • y).re < r ∧ r < (T • y).re ∧
      Int.fract (S • y).re = aw (k+1) ∧ Int.fract r = a ∧ Int.fract (T • y).re = aw k ∧
      finiteOriginOpenVisitOccupied t R w v d δ (S • y).re r ∧
      finiteOriginOpenVisitOccupied t R w v d ε r (T • y).re := by
  intro v G H frame ideal phase hγ ha hW
  obtain ⟨δ,y,hy,hInf,hStart⟩ := hW (k+1)
  obtain ⟨η,u,hu,hEta,hEnd⟩ := hW k
  have he : u = y := klein_injective (hu.symm.trans hy)
  rw [he] at hEnd
  have hCorner : G 0 = H (k+1) ∧ G 1 = H k := by
    rcases hSide with h | h
    · have hc := actual_finite_klein_seam_corners R.geometry.atlas v w 0 k h
        (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (d:SL(2,ℝ))
        (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
      exact ⟨hc.1,hc.2.1⟩
    · have hc := actual_finite_klein_seam_corners R.geometry.atlas w v k 0 h
        (finiteOriginKleinChart t R w) (finiteOriginKleinChart t R v) (d:SL(2,ℝ))
        (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)
      exact ⟨hc.2.1.symm,hc.1.symm⟩
  have hS : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (G 0) = Complex.I :=
    (congrArg _ hCorner.1).trans hInf
  obtain ⟨ε,hEps,hShared,_,hL,hU,hOccS,hOccT⟩ :=
    actual_finite_folded_marked_open_visits_occupied t R hN i w k hSide ab hw d δ y hy hInf
  have hT : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame ε)) (G 1) = Complex.I :=
    (congrArg _ hCorner.2).trans hEps
  obtain ⟨n,hn⟩ := actual_finite_folded_marked_root_phase_congruent t R hN i w k hSide ab hw
    d δ γ y hy hS hγ
  have hPhase : Int.fract (phase δ) = a := by
    rw [show phase δ = (n:ℝ)+phase γ from hn,Int.fract_intCast_add,←ha]
  have hPhaseS : Int.fract (frame δ • y).re = aw (k+1) := by
    rw [←hStart]
    exact Int.fract_eq_self.mpr (hAw (k+1))
  have hPhaseT : Int.fract (frame ε • y).re = aw k := by
    rw [finiteOrigin_cubic_root_abscissa_phase_of_marked_lifts t R ε η (H k)
      (finiteOriginKleinTileCorner_norm t R (w,d) k) y hEps hEta,←hEnd]
    exact Int.fract_eq_self.mpr (hAw k)
  exact ⟨δ,ε,y,hy,hShared,hS,hT,hL,hU,hPhaseS,hPhase,hPhaseT,hOccS,hOccT⟩

/-- The original ideal phase of a true folded leaf lies between the
two marked cubic endpoint phases of its two occupied visits. This
also applies to the root fold with phase zero. -/
theorem actual_finite_folded_marked_visit_corner_phases (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (t.val.1.numLeaves+1)) (w : Vertex (.inl t.val)) (k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) (R.leafLabels i).val 0 w k ∨
      AdjacentSides (.inl t.val) w k (R.leafLabels i).val 0)
    (ab : ℝ × ℝ) (hw : vertexAngles (.inl t.val) w = some ab)
    (d γ : R.cusps.lift.group) (a : ℝ) (aw : Fin 3 → ℝ)
    (hAw : ∀ j, aw j ∈ Ico (0:ℝ) 1) :
    let v := (R.leafLabels i).val
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    let frame (δ : R.cusps.lift.group) := (finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ))
    let ideal (δ : R.cusps.lift.group) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (G 2)
    let phase (δ : R.cusps.lift.group) := (ideal δ).re/(1-(ideal δ).im)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame γ)) (G 0) = Complex.I →
    a = Int.fract (phase γ) →
    (∀ j, ∃ (δ : R.cusps.lift.group) (y : ℍ),
      finiteOriginKleinDualCenter t R (w,d) = klein y ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (H j) = Complex.I ∧
      aw j = (frame δ • y).re) →
    ∃ (δ ε : R.cusps.lift.group) (y : ℍ),
      let S := frame δ
      let T := frame ε
      let r := phase δ
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 0) = Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 1) = Complex.I ∧
      (S • y).re < r ∧ r < (T • y).re ∧
      Int.fract (S • y).re = aw (k+1) ∧ Int.fract r = a ∧ Int.fract (T • y).re = aw k ∧
      finiteOriginOpenVisitOccupied t R w v d δ (S • y).re r ∧
      finiteOriginOpenVisitOccupied t R w v d ε r (T • y).re := by
  intro v G H frame ideal phase hγ ha hW
  obtain ⟨δ,ε,y,_,_,hS,hT,hL,hU,h₀,h₁,h₂,hOS,hOT⟩ :=
    actual_finite_folded_marked_visit_corner_phases_with_endpoints t R hN i w k hSide ab hw
      d γ a aw hAw hγ ha hW
  exact ⟨δ,ε,y,hS,hT,hL,hU,h₀,h₁,h₂,hOS,hOT⟩

end WP.V5.Brownian.BC
