import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedRootArcs
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOrdinaryRedWindowArea

/-! Exact original area for either prescribed marked visit of each
ordinary seam, with the true root scales and visit angle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation

/-- Every ordinary seam, including the edge to a folded leaf, has its
exact strip area for any prescribed valid root frames of its two visits. -/
theorem actual_finite_ordinary_marked_red_visit_angular_mass
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε : (F.realize t).cusps.lift.group) :
    let R := F.realize t
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let Λ := finiteCofiniteGroup F t
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let N := T*S⁻¹
    let E := klein ⁻¹' segment ℝ (finiteOriginKleinDualCenter t R (v,d))
      (finiteOriginKleinDualCenter t R (w,d))
    let mass (B A : SL(2,ℝ)) := ∀ u q : ℝ, u < q →
      Ioo u q ⊆ (fun y : ℍ => (A • y).re) '' E → Ioo u q ⊆ Ico (0:ℝ) 1 →
      let c := redArcPhysicalCenter B
      let ρ := 1/|B 1 0|
      fullAreaUpstairsKernel Λ {z | P⁻¹ • finiteOriginLift F (t,z) ∈
        developedAbove (originRedHeight Δ P) (Ioo u q) 0} =
          (area Λ.val univ)⁻¹ * ENNReal.ofReal
            (redArcAbscissaAngle c ρ q-redArcAbscissaAngle c ρ u)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    mass N S ∧ mass N⁻¹ T := by
  intro R Δ P Λ G S T N E mass hS hT
  obtain ⟨hN₀,hArc⟩ := actual_finite_ordinary_seam_marked_root_red_arc
    t R hN v w j k hSide d δ ε hS hT
  have hPlay (z : ℍ) : N • (S • z) = T • z := by
    dsimp only [N]
    rw [mul_smul,inv_smul_smul]
  constructor
  · intro u q huq hIn hPer
    exact finiteOrigin_actual_marked_red_cut_angle_probability F t E N S hN₀ u q huq hIn hPer
      (fun z hz => (hArc z hz).1) (fun z hz => (hArc z hz).2.2)
  · have hN₁ : N⁻¹ 1 0 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      exact neg_ne_zero.mpr hN₀
    intro u q huq hIn hPer
    apply finiteOrigin_actual_marked_red_cut_angle_probability F t E N⁻¹ T hN₁ u q huq hIn hPer
    · exact fun z hz => (hArc z hz).2.1
    · intro z hz
      have h := (hArc z hz).2.2
      rw [hPlay] at h
      rw [←hPlay z,inv_smul_smul,hPlay]
      exact h.symm

end WP.V5.Brownian.BC
