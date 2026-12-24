import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedOrdinaryArcs
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcEndpointArea

/-! Every measured subwindow of either true original ordinary red
occurrence has its exact angular mass on the original full-area law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation

private theorem physical_circle_quad_of_height_tie (A : SL(2,ℝ)) (q : ℍ)
    (h : (A • q).im = q.im) :
    (A 1 0*q.re+A 1 1)^2+(A 1 0*q.im)^2 = 1 := by
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hD : M.det.val = 1 := A.det_coe
  change (M • q).im = q.im at h
  rw [UpperHalfPlane.im_smul_eq_div_normSq,hD,abs_one,one_mul] at h
  have hDen : 0 < Complex.normSq (UpperHalfPlane.denom M q) :=
    UpperHalfPlane.normSq_denom_pos M q.im_ne_zero
  have hh := (div_eq_iff hDen.ne').mp h
  have he : Complex.normSq (UpperHalfPlane.denom M q) = 1 :=
    mul_left_cancel₀ q.im_pos.ne' (by simpa only [mul_one] using hh.symm)
  change Complex.normSq ((A 1 0:ℂ)*(q:ℂ)+A 1 1) = 1 at he
  simpa [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two] using he

/-- A measured strip on the same actual marked red graph is the
angular difference of the true circle defined by its equal heights. -/
theorem finiteOrigin_actual_marked_red_cut_angle_probability
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (E : Set ℍ)
    (B A : SL(2,ℝ)) (hB : B 1 0 ≠ 0) (u q : ℝ) (huq : u < q)
    (hIn : Ioo u q ⊆ (fun y : ℍ => (A • y).re) '' E)
    (hPeriod : Ioo u q ⊆ Ico (0:ℝ) 1) :
    let R := F.realize t
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let Λ := finiteCofiniteGroup F t
    let c := redArcPhysicalCenter B
    let ρ := 1/|B 1 0|
    (∀ y ∈ E, A • y ∈ frontier (originHeightCell Δ P)) →
    (∀ y ∈ E, (B • (A • y)).im = (A • y).im) →
    fullAreaUpstairsKernel Λ {z | P⁻¹ • finiteOriginLift F (t,z) ∈
        developedAbove (originRedHeight Δ P) (Ioo u q) 0} =
      (area Λ.val univ)⁻¹ * ENNReal.ofReal
        (redArcAbscissaAngle c ρ q-redArcAbscissaAngle c ρ u) := by
  intro R Δ P Λ c ρ hF hTie
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  apply finiteOrigin_actual_red_arc_exact_endpoint_probability F t B hB u q huq hPeriod
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hIn hx
    have hh := hF y hy
    rw [frontier_originHeightCell_eq_red_graph Δ P p hp hForm] at hh
    rw [←show (A • y).im = _ from hh]
    exact (A • y).im_pos
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hIn hx
    have hh := hF y hy
    rw [frontier_originHeightCell_eq_red_graph Δ P p hp hForm] at hh
    change (B 1 0*(A • y).re+B 1 1)^2+
      (B 1 0*originRedHeight Δ P (A • y).re)^2 = 1
    rw [←show (A • y).im = _ from hh]
    exact physical_circle_quad_of_height_tie B (A • y) (hTie y hy)

/-- The two actual ordinary red copies have their genuine fixed circle
denominators on the full physical chord, including a folded leaf ray.
Each abscissa subwindow of a copy in the original period has the angular
area determined by those very same circles and abscissas. -/
theorem actual_finite_ordinary_dual_edge_red_window_angular_mass
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (d : (F.realize t).cusps.lift.group) :
    let R := F.realize t
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let Λ := finiteCofiniteGroup F t
    let E := klein ⁻¹' segment ℝ (finiteOriginKleinDualCenter t R (v,d))
      (finiteOriginKleinDualCenter t R (w,d))
    ∃ δ σ : Δ,
      let S := P⁻¹*(δ:SL(2,ℝ))
      let M := inFrame P (σ:SL(2,ℝ))
      let T := M*S
      let mass (B A : SL(2,ℝ)) := ∀ u q : ℝ, u < q →
        Ioo u q ⊆ (fun y : ℍ => (A • y).re) '' E → Ioo u q ⊆ Ico (0:ℝ) 1 →
        let c := redArcPhysicalCenter B
        let ρ := 1/|B 1 0|
        fullAreaUpstairsKernel Λ {z | P⁻¹ • finiteOriginLift F (t,z) ∈
          developedAbove (originRedHeight Δ P) (Ioo u q) 0} =
            (area Λ.val univ)⁻¹ *
            ENNReal.ofReal (redArcAbscissaAngle c ρ q-redArcAbscissaAngle c ρ u)
      mass M S ∧ mass M⁻¹ T := by
  intro R Δ P Λ E
  obtain ⟨δ,σ,hM,hArc⟩ := actual_finite_ordinary_seam_root_red_arcs t R hN v w j k hSide d
  let S := P⁻¹*(δ:SL(2,ℝ))
  let M := inFrame P (σ:SL(2,ℝ))
  let T := M*S
  have hMul (y : ℍ) : T • y = M • (S • y) := mul_smul _ _ _
  refine ⟨δ,σ,?_,?_⟩
  · intro u q huq hIn hPeriod
    exact finiteOrigin_actual_marked_red_cut_angle_probability F t E M S hM u q huq hIn hPeriod
      (fun y hy => (hArc y hy).1) (fun y hy => (hArc y hy).2.2.2.1)
  · have hM' : M⁻¹ 1 0 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      exact neg_ne_zero.mpr hM
    intro u q huq hIn hPeriod
    apply finiteOrigin_actual_marked_red_cut_angle_probability F t E M⁻¹ T hM' u q huq hIn hPeriod
    · intro y hy
      rw [hMul]
      exact (hArc y hy).2.2.1
    · intro y hy
      rw [hMul,inv_smul_smul]
      exact (hArc y hy).2.2.2.1.symm

end WP.V5.Brownian.BC
