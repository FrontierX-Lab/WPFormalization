import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngle
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionAngular

/-! Unit residue in a transverse coordinate, with the positive angular convention. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight

open WP.External.TopPairing

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L : OpenComplexLineFrames C}
    (w : Weight L) (s : OpenLineSection L) (D : OpenComplexLineConnection C L)
    {i : I} {x : RealModel d} {ε : ℝ}

open Pieces.Moving.Radial

theorem angle_apply (hx : x ∈ C.chart i) (hs : s.coord i x ≠ 0) (v : RealModel d) :
    angle s D i x ![v] = ((s.coord i x)⁻¹ * fderiv ℝ (s.coord i) x v).im / (2 * Real.pi) -
      realChernCoefficient (D.localForm i x ![v]) := by
  have hd := ((s.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).differentiableAt (by simp)
  rw [angle, inverse_gauge hd hs]
  change realChernCoefficient (-((s.coord i x)⁻¹ * fderiv ℝ (s.coord i) x v) -
    D.localForm i x ![v]) = _
  rw [map_sub, map_neg]
  simp only [realChernCoefficient, _root_.smul_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

theorem angle_disk {q : ℂ → RealModel d} (hq : ContDiff ℝ ∞ q)
    (hx : q 0 ∈ C.chart i) (he : s.coord i ∘ q =ᶠ[𝓝 (0 : ℂ)] id) :
    Tendsto (fun z => angle s D i (q z) ![fderiv ℝ q z (Complex.I * z)])
      (𝓝[≠] (0 : ℂ)) (𝓝 ((2 * Real.pi)⁻¹)) := by
  let v := fun z => fderiv ℝ q z (Complex.I * z)
  let P := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := RealModel d) (F := ℂ) (0 : Fin 1)
  have h₁ := ((D.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).continuousAt.comp
    (hq.continuous.continuousAt (x := 0))
  have h₂ : ContinuousAt v 0 :=
    (hq.continuous_fderiv (by simp)).continuousAt.clm_apply
      (continuousAt_const.mul continuousAt_id)
  let u := fun z => realChernCoefficient (P.symm (D.localForm i (q z)) (v z))
  have hu : ContinuousAt u 0 := realChernCoefficient.continuous.continuousAt.comp
    ((P.symm.continuous.continuousAt.comp h₁).clm_apply h₂)
  have hu₀ : u 0 = 0 := by simp [u, v]
  have hlim := ((tendsto_const_nhds (x := (2 * Real.pi)⁻¹)).sub
    (hu.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))))
  rw [hu₀, sub_zero] at hlim
  refine hlim.congr' ?_
  have hi := hq.continuous.continuousAt.tendsto.eventually ((C.chartOpen i).eventually_mem hx)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (he.eventuallyEq_nhds.and hi),
    self_mem_nhdsWithin] with z hz hne
  have hn : z ≠ 0 := hne
  have he' : s.coord i (q z) = z := hz.1.eq_of_nhds
  have hd := ((s.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hz.2)).differentiableAt
    (by simp)
  have hd' : fderiv ℝ (s.coord i) (q z) (v z) = Complex.I * z := by
    have h := hz.1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hd (hq.differentiable (by simp) _), fderiv_id] at h
    exact DFunLike.congr_fun h _
  change _ - u z = angle s D i (q z) ![v z]
  rw [angle_apply s D hz.2 (he'.trans_ne hn), he', hd', mul_left_comm, inv_mul_cancel₀ hn,
    mul_one, Complex.I_im, one_div]
  refine congrArg (fun m => _ - realChernCoefficient (m ![v z])) (P.apply_symm_apply _)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight
