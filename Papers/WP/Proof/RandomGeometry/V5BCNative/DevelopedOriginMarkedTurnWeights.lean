import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginExactVisitAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicTurnMass

/-! Exact positive angular weights at the actual marked corners of the
original cyclic red development, in the same visit coordinates as area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- At a common physical join the absolute-angle change is the
difference of the departure and arrival arccosine strip coordinates. -/
theorem finiteOrigin_marked_arc_turn_eq_strip_angles (B C : SL(2,ℝ)) (x : ℝ) :
    finiteOriginMarkedArcAngle B x-finiteOriginMarkedArcAngle C x =
      Real.arccos ((x-redArcPhysicalCenter C)/(1/|C 1 0|))-
        Real.arccos ((x-redArcPhysicalCenter B)/(1/|B 1 0|)) := by
  simp only [finiteOriginMarkedArcAngle,redArcAbscissaAngle]
  ring

/-- In any three correctly marked root frames at one actual cubic
center, the three actual angular-strip turns are positive and sum to π.
The angles here are the arc-integration values on the same abscissas. -/
theorem actual_finite_cubic_marked_arc_turn_weights (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) v = some ab) (d : R.cusps.lift.group)
    (y : ℍ) (hy : finiteOriginKleinDualCenter t R (v,d) = klein y)
    (δ : Fin 3 → R.cusps.lift.group) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S (j : Fin 3) := P⁻¹*(δ j:SL(2,ℝ))
    let M (j k : Fin 3) := S k*(S j)⁻¹
    let a (j k : Fin 3) :=
      finiteOriginMarkedArcAngle (M j k) (finiteOriginKleinRootAbscissa (S j) (klein y))
    (∀ j, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S j)) (G j) = Complex.I) →
    (∀ j, a j (j+1)-a j (j+2) ∈ Ioo (0:ℝ) Real.pi) ∧
      (∑ j : Fin 3, (a j (j+1)-a j (j+2))) = Real.pi := by
  intro P G S M a hS
  let Δ := R.cusps.lift.group
  have hRed (j : Fin 3) : S j • y ∈ frontier (originHeightCell Δ P) :=
    (actual_finite_marked_cubic_corner_strict_in_out t R hN v ab hv d (δ j) j y hy (hS j)).1
  have hCell (j : Fin 3) : S j • y ∈ originHeightCell Δ P :=
    ((finiteOrigin_actual_red_frontier_iff_deck_tie t R (S j • y)).mp (hRed j)).1
  have hDeck (j k : Fin 3) : M j k = inFrame P ((δ k*(δ j)⁻¹:Δ):SL(2,ℝ)) := by
    simp only [M,S,inFrame,mul_inv_rev,inv_inv,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hAct (j k : Fin 3) : M j k • (S j • y) = S k • y := by
    dsimp only [M]
    rw [mul_smul,inv_smul_smul]
  have hTie (j k : Fin 3) : (M j k • (S j • y)).im = (S j • y).im := by
    rw [hAct]
    have h₀ := hCell j (δ k*(δ j)⁻¹)
    have h₁ := hCell k (δ j*(δ k)⁻¹)
    rw [←hDeck j k,hAct] at h₀
    rw [←hDeck k j,hAct] at h₁
    exact le_antisymm h₀ h₁
  obtain ⟨hLocal,hMass⟩ := actual_finite_cubic_marked_turning_mass_eq_pi t R v d y δ
    (fun j => ⟨hS j,hRed j⟩)
  have ha (j k : Fin 3) (hM : M j k 1 0 ≠ 0) :
      a j k = redArcEndpointAngle (redArcPhysicalCenter (M j k)) (S j • y) :=
    finiteOrigin_marked_arc_angle_at_finite_tie (S j) (M j k) hM y (hTie j k)
  have hDiff (j : Fin 3) : a j (j+1)-a j (j+2) =
      redArcEndpointAngle (redArcPhysicalCenter (M j (j+1))) (S j • y) -
        redArcEndpointAngle (redArcPhysicalCenter (M j (j+2))) (S j • y) := by
    rw [ha j (j+1) (hLocal j).1,ha j (j+2) (hLocal j).2.1]
  refine ⟨fun j => ?_,?_⟩
  · rw [hDiff]
    exact (hLocal j).2.2
  · simp only [hDiff]
    exact hMass

/-- The two complete visits at an actual ideal folded end contribute
exactly π in the actual angular-strip coordinates, with either genuine
orientation of the adjacent marked frames. -/
theorem actual_finite_folded_marked_arc_turn_weight (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε : R.cusps.lift.group) (y : ℍ) (p : ℂ) (hp : ‖p‖ = 1)
    (hEnd : (finiteOriginKleinDualCenter t R (v,d) = klein y ∧ finiteOriginKleinDualCenter t R (w,d) = p) ∨
      (finiteOriginKleinDualCenter t R (v,d) = p ∧ finiteOriginKleinDualCenter t R (w,d) = klein y)) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let M := T*S⁻¹
    let r := finiteOriginKleinRootAbscissa S p
    let s := finiteOriginKleinRootAbscissa T p
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    (((S • y).re < r ∧ s < (T • y).re) →
      finiteOriginMarkedArcAngle M r-finiteOriginMarkedArcAngle M⁻¹ s = Real.pi) ∧
    (((T • y).re < s ∧ r < (S • y).re) →
      finiteOriginMarkedArcAngle M⁻¹ s-finiteOriginMarkedArcAngle M r = Real.pi) := by
  intro P G S T M r s hS hT
  obtain ⟨hA,hB⟩ := actual_finite_ordinary_marked_visit_ideal_angles t R hN v w j k hSide
    d δ ε y p hp hEnd hS hT
  constructor
  · rintro ⟨h₀,h₁⟩
    rw [show finiteOriginMarkedArcAngle M r = _ from hA.1 h₀,
      show finiteOriginMarkedArcAngle M⁻¹ s = _ from hB.2 h₁]
    ring
  · rintro ⟨h₀,h₁⟩
    rw [show finiteOriginMarkedArcAngle M⁻¹ s = _ from hB.1 h₀,
      show finiteOriginMarkedArcAngle M r = _ from hA.2 h₁]
    ring

end WP.V5.Brownian.BC
