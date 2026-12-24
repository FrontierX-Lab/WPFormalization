import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCoareaLocal

/-! The original noncritical domain has embedded Green coordinate charts
on the actual metric quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- Each noncritical point admits exactly the kind of original embedded
coordinate piece required for local physical coarea. -/
theorem actual_green_regular_chart_exists
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (q : OrbitSurface Γ) (hq : q ∈ U \ {o}) (hNZ : 0 < greenGradientNorm Γ U o u hHarmonic q) :
    ∃ (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (W : Set (ℝ × ℝ)),
      let f := fun p => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (e.symm p))
      IsOpen W ∧ W ⊆ e.target ∧ (∀ z : ℂ, (e z).1 = realComplexLift Γ u z) ∧
      ContDiffOn ℝ 1 e.symm W ∧ (∀ p ∈ W, DifferentiableAt ℝ e (e.symm p)) ∧
      (∀ p ∈ W, 0 < (e.symm p).im) ∧
      (∀ p ∈ W, f p ∈ U \ {o}) ∧ InjOn f W ∧ IsOpen (f '' W) ∧ q ∈ f '' W := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  let O := U \ {o}
  let R := {p ∈ O | 0 < greenGradientNorm Γ U o u hHarmonic p}
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hR : IsOpen R :=
    (greenGradientNorm_continuousOn Γ U o u hHarmonic hU).isOpen_inter_preimage hO isOpen_Ioi
  let F := realComplexLift Γ u
  have hF : ContDiffAt ℝ 1 F (z : ℂ) := (hHarmonic z hq).1.of_le (by norm_num)
  have hNZ' : fderiv ℝ F (z : ℂ) ≠ 0 := by
    intro hz
    rw [greenGradientNorm_projection Γ U o u hHarmonic z hq] at hNZ
    unfold complexGradientDensity at hNZ
    change 0 < Real.sqrt (z.im ^ 2 * ((fderiv ℝ F (z : ℂ) 1)^2 +
      (fderiv ℝ F (z : ℂ) Complex.I)^2)) at hNZ
    simp [hz] at hNZ
  obtain ⟨A, e, he, hE, hInv⟩ := exists_real_regular_level_chart_with_coordinates F z hF hNZ'
  obtain ⟨D, V, hV, hDC, hDD⟩ := contDiffAt_one_iff.mp hInv
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨ρ, hρ, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  let B := ball z ρ ∩ OrbitSurface.projection Γ ⁻¹' R
  have hB : IsOpen B := isOpen_ball.inter (hR.preimage (OrbitSurface.continuous_projection Γ))
  let C := UpperHalfPlane.coe '' B
  have hC : IsOpen C := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hB
  have hzC : (z : ℂ) ∈ C := ⟨z, ⟨mem_ball_self hρ, hq, hNZ⟩, rfl⟩
  let W := ball (e (z : ℂ)) η ∩ e '' (e.source ∩ C)
  have hW : IsOpen W := isOpen_ball.inter (e.isOpen_image_source_inter hC)
  have hWv : W ⊆ V := inter_subset_left.trans hηV
  have hWt : W ⊆ e.target := fun p hp => by
    obtain ⟨w, hw, rfl⟩ := hp.2
    exact e.map_source hw.1
  have hzW : e (z : ℂ) ∈ W := ⟨mem_ball_self hη, ⟨z, ⟨he, hzC⟩, rfl⟩⟩
  let f (p : ℝ × ℝ) := OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (e.symm p))
  have hOfComplex (w : ℍ) : (UpperHalfPlane.ofComplex (w : ℂ) : ℍ) = w :=
    UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos
  have hRep (p : ℝ × ℝ) (hp : p ∈ W) : e.symm p ∈ C := by
    obtain ⟨w, hw, rfl⟩ := hp.2
    rw [e.left_inv hw.1]
    exact hw.2
  have hLift (p : ℝ × ℝ) (hp : p ∈ W) : UpperHalfPlane.ofComplex (e.symm p) ∈ B := by
    obtain ⟨w, hw, heq⟩ := hRep p hp
    have hId : UpperHalfPlane.ofComplex (e.symm p) = w :=
      heq ▸ hOfComplex w
    exact hId.symm ▸ hw
  have hPos (p : ℝ × ℝ) (hp : p ∈ W) : 0 < (e.symm p).im := by
    obtain ⟨w, hw, heq⟩ := hRep p hp
    rw [← heq]
    exact w.im_pos
  have hSmooth : ContDiffOn ℝ 1 e.symm W := fun p hp =>
    (contDiffAt_one_iff.mpr ⟨D, W, hW.mem_nhds hp, hDC.mono hWv,
      fun x hx => hDD x (hWv hx)⟩).contDiffWithinAt
  have hFwd (p : ℝ × ℝ) (hp : p ∈ W) : DifferentiableAt ℝ e (e.symm p) := by
    let w := UpperHalfPlane.ofComplex (e.symm p)
    have hD : OrbitSurface.projection Γ w ∈ O := (hLift p hp).2.1
    have hZ : (w : ℂ) = e.symm p :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hPos p hp))
    have hFw := ((hHarmonic w hD).1.differentiableAt (by norm_num)).prodMk A.differentiableAt
    rw [show (e : ℂ → ℝ × ℝ) = fun z => (F z, A z) from funext hE, ← hZ]
    exact hFw
  have hInj : InjOn f W := by
    intro p hp t ht heq
    have hx := hIso.injective (a₁ := ⟨UpperHalfPlane.ofComplex (e.symm p), (hLift p hp).1⟩)
      (a₂ := ⟨UpperHalfPlane.ofComplex (e.symm t), (hLift t ht).1⟩) heq
    have hEq := congrArg (fun w : ball z ρ => (w.val : ℂ)) hx
    change (UpperHalfPlane.ofComplex (e.symm p) : ℂ) = (UpperHalfPlane.ofComplex (e.symm t) : ℂ) at hEq
    rw [show (UpperHalfPlane.ofComplex (e.symm p) : ℂ) = e.symm p from
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hPos p hp)),
      show (UpperHalfPlane.ofComplex (e.symm t) : ℂ) = e.symm t from
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hPos t ht))] at hEq
    exact e.symm.injOn (hWt hp) (hWt ht) hEq
  have hImage : f '' W =
      OrbitSurface.projection Γ '' (UpperHalfPlane.coe ⁻¹' (e.symm '' W)) := by
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨UpperHalfPlane.ofComplex (e.symm s), ⟨s, hs, ?_⟩, rfl⟩
      exact (congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hPos s hs))).symm
    · rintro ⟨w, ⟨s, hs, hw⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      change OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (e.symm s)) = OrbitSurface.projection Γ w
      rw [show e.symm s = (w : ℂ) from hw, hOfComplex]
  have hOutOpen : IsOpen (f '' W) := by
    rw [hImage]
    exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      ((e.isOpen_image_symm_of_subset_target hW hWt).preimage UpperHalfPlane.continuous_coe)
  have hMem : OrbitSurface.projection Γ z ∈ f '' W := by
    refine ⟨e (z : ℂ), hzW, ?_⟩
    change OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (e.symm (e (z : ℂ)))) = _
    rw [e.left_inv he, hOfComplex]
  exact ⟨e, W, hW, hWt, fun x => congrArg Prod.fst (hE x), hSmooth, hFwd, hPos,
    fun p hp => (hLift p hp).2.1, hInj, hOutOpen, hMem⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
