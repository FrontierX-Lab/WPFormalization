import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOpenMarkedWindows
import Mathlib.MeasureTheory.Function.Floor

/-! Actual marked cubic endpoint phases for both directions of the same
physical original ordinary edge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- A genuine finite corner's horizontal phase is independent of its
marked original root lift. -/
theorem finiteOrigin_cubic_root_abscissa_phase_of_marked_lifts (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (δ ε : R.cusps.lift.group) (p : ℂ) (hp : ‖p‖ = 1)
    (y : ℍ) :
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) p = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) p = Complex.I →
    Int.fract (S • y).re = Int.fract (T • y).re := by
  intro P S T hS hT
  obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period t R δ ε p hp hS hT
  rw [hn y,UpperHalfPlane.vadd_re,Int.fract_intCast_add]

/-- A readout of four literal cubic corner phases identifies both
increasing marked intervals of their shared physical edge. -/
theorem actual_finite_cubic_marked_visit_corner_phases_with_centers (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) v = some ab)
    (hw : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d : R.cusps.lift.group) (av aw : Fin 3 → ℝ)
    (hAv : ∀ i, av i ∈ Ico (0:ℝ) 1) (hAw : ∀ i, aw i ∈ Ico (0:ℝ) 1) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    let frame (δ : R.cusps.lift.group) := P⁻¹*(δ:SL(2,ℝ))
    (∀ i, ∃ (δ : R.cusps.lift.group) (y : ℍ),
      finiteOriginKleinDualCenter t R (v,d) = klein y ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (G i) = Complex.I ∧
      av i = (frame δ • y).re) →
    (∀ i, ∃ (δ : R.cusps.lift.group) (y : ℍ),
      finiteOriginKleinDualCenter t R (w,d) = klein y ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (H i) = Complex.I ∧
      aw i = (frame δ • y).re) →
    ∃ (δ ε : R.cusps.lift.group) (y z : ℍ),
      let S := frame δ
      let T := frame ε
      finiteOriginKleinDualCenter t R (v,d) = klein y ∧
      finiteOriginKleinDualCenter t R (w,d) = klein z ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I ∧
      (S • z).re < (S • y).re ∧ (T • y).re < (T • z).re ∧
      Int.fract (S • z).re = aw (k+1) ∧ Int.fract (S • y).re = av j ∧
      Int.fract (T • y).re = av (j+1) ∧ Int.fract (T • z).re = aw k ∧
      finiteOriginOpenVisitOccupied t R v w d δ (S • z).re (S • y).re ∧
      finiteOriginOpenVisitOccupied t R v w d ε (T • y).re (T • z).re := by
  intro P G H frame hV hW
  obtain ⟨δ,y,hy,hS,hav⟩ := hV j
  obtain ⟨ε,y',hy',hT,hav'⟩ := hV (j+1)
  obtain ⟨η,z,hz,hU,haw⟩ := hW (k+1)
  obtain ⟨η',z',hz',hU',haw'⟩ := hW k
  have hEq : y' = y := klein_injective (hy'.symm.trans hy)
  have hEqW : z' = z := klein_injective (hz'.symm.trans hz)
  rw [hEq] at hav'
  rw [hEqW] at haw'
  obtain ⟨hs,ht,hLS,hLT,_,_⟩ :=
    actual_finite_cubic_seam_marked_root_visit_intervals t R hN v w ab ef hv hw
      j k hSide d δ ε y z hy hz hS hT
  have hn (i : Fin 3) : ‖H i‖ = 1 := finiteOriginKleinTileCorner_norm t R (w,d) i
  have hP₀ : Int.fract (frame δ • z).re = aw (k+1) := by
    rw [finiteOrigin_cubic_root_abscissa_phase_of_marked_lifts t R δ η (H (k+1)) (hn (k+1)) z hs hU,
      ←haw]
    exact Int.fract_eq_self.mpr (hAw (k+1))
  have hP₁ : Int.fract (frame ε • z).re = aw k := by
    rw [finiteOrigin_cubic_root_abscissa_phase_of_marked_lifts t R ε η' (H k) (hn k) z ht hU',←haw']
    exact Int.fract_eq_self.mpr (hAw k)
  have hP₂ : Int.fract (frame δ • y).re = av j := by
    rw [←hav]
    exact Int.fract_eq_self.mpr (hAv j)
  have hP₃ : Int.fract (frame ε • y).re = av (j+1) := by
    rw [←hav']
    exact Int.fract_eq_self.mpr (hAv (j+1))
  obtain ⟨hOccS,hOccT⟩ := actual_finite_cubic_marked_open_visits_occupied t R hN
    v w ab ef hv hw j k hSide d δ ε y z hy hz hS hT
  exact ⟨δ,ε,y,z,hy,hz,hS,hT,hLS,hLT,hP₀,hP₂,hP₃,hP₁,hOccS,hOccT⟩

/-- A readout of four literal cubic corner phases identifies both
increasing marked intervals of their shared physical edge. -/
theorem actual_finite_cubic_marked_visit_corner_phases (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) v = some ab)
    (hw : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d : R.cusps.lift.group) (av aw : Fin 3 → ℝ)
    (hAv : ∀ i, av i ∈ Ico (0:ℝ) 1) (hAw : ∀ i, aw i ∈ Ico (0:ℝ) 1) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    let frame (δ : R.cusps.lift.group) := P⁻¹*(δ:SL(2,ℝ))
    (∀ i, ∃ (δ : R.cusps.lift.group) (y : ℍ),
      finiteOriginKleinDualCenter t R (v,d) = klein y ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (G i) = Complex.I ∧
      av i = (frame δ • y).re) →
    (∀ i, ∃ (δ : R.cusps.lift.group) (y : ℍ),
      finiteOriginKleinDualCenter t R (w,d) = klein y ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ)) (H i) = Complex.I ∧
      aw i = (frame δ • y).re) →
    ∃ (δ ε : R.cusps.lift.group) (y z : ℍ),
      let S := frame δ
      let T := frame ε
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I ∧
      (S • z).re < (S • y).re ∧ (T • y).re < (T • z).re ∧
      Int.fract (S • z).re = aw (k+1) ∧ Int.fract (S • y).re = av j ∧
      Int.fract (T • y).re = av (j+1) ∧ Int.fract (T • z).re = aw k ∧
      finiteOriginOpenVisitOccupied t R v w d δ (S • z).re (S • y).re ∧
      finiteOriginOpenVisitOccupied t R v w d ε (T • y).re (T • z).re := by
  intro P G H frame hV hW
  obtain ⟨δ,ε,y,z,_,_,hS,hT,hLS,hLT,h₀,h₁,h₂,h₃,hOS,hOT⟩ :=
    actual_finite_cubic_marked_visit_corner_phases_with_centers t R hN v w ab ef hv hw
      j k hSide d av aw hAv hAw hV hW
  exact ⟨δ,ε,y,z,hS,hT,hLS,hLT,h₀,h₁,h₂,h₃,hOS,hOT⟩

end WP.V5.Brownian.BC
