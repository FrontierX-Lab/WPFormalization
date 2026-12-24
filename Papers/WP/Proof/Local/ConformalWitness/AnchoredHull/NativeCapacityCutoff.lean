import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCapacity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual compactly supported smooth tests on the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- A point in the original surface has a compact neighborhood with a
genuine smooth compactly supported cutoff equal to one near it. -/
theorem actual_native_smooth_compact_neighborhood_cutoff
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : OrbitSurface Γ) :
    ∃ (K : Set (OrbitSurface Γ)) (v : OrbitSurface Γ → ℝ),
      IsCompact K ∧ o ∈ interior K ∧
      (∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (z : ℂ)) ∧ HasCompactSupport v ∧
      (∀ q, 0 ≤ v q) ∧
      ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ K ⊆ V ∧ EqOn v (fun _ => 1) V := by
  classical
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Γ o
  obtain ⟨ρ,hρ,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
  let B := ball x ρ
  let W := UpperHalfPlane.coe '' B
  have hW : IsOpen W := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hxW : (x : ℂ) ∈ W := ⟨x,mem_ball_self hρ,rfl⟩
  obtain ⟨s,hs,hS⟩ := Metric.isOpen_iff.mp hW _ hxW
  let r := s / 3
  have hr : 0 < r := by positivity
  have h2 : closedBall (x : ℂ) (2*r) ⊆ W := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hS
  let b : ContDiffBump (x : ℂ) := ⟨r,2*r,hr,by linarith only [hr]⟩
  let A := OrbitSurface.projection Γ '' B
  let j := Function.invFunOn (OrbitSurface.projection Γ) B
  let v := A.piecewise (fun q => b (j q : ℂ)) (fun _ => 0)
  have hA : IsOpen A := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_ball
  have hInj : InjOn (OrbitSurface.projection Γ) B := by
    intro z hz w hw h
    exact congrArg Subtype.val (hIso.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) h)
  have hvB (w : ℍ) (hw : w ∈ B) : v (OrbitSurface.projection Γ w) = b (w : ℂ) := by
    have hMem : OrbitSurface.projection Γ w ∈ A := ⟨w,hw,rfl⟩
    have hLeft : j (OrbitSurface.projection Γ w) = w := hInj.leftInvOn_invFunOn hw
    simp [v,hMem,hLeft]
  have hF (y : ℍ) (hy : y ∈ B) : ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (y : ℂ) := by
    have hEq : realComplexLift Γ v =ᶠ[𝓝 (y : ℂ)] (b : ℂ → ℝ) := by
      filter_upwards [hW.mem_nhds (show (y : ℂ) ∈ W from ⟨y,hy,rfl⟩)] with p hp
      obtain ⟨z,hz,rfl⟩ := hp
      exact (realComplexLift_projection Γ v z).trans (hvB z hz)
    exact (b.contDiff.contDiffAt : ContDiffAt ℝ (⊤ : ENat) (b : ℂ → ℝ) (y : ℂ)).congr_of_eventuallyEq hEq
  have hC (t : ℝ) (ht : t ≤ 2*r) : ∀ p ∈ closedBall (x : ℂ) t,
      UpperHalfPlane.ofComplex p ∈ B := by
    intro p hp
    obtain ⟨y,hy,he⟩ := h2 (closedBall_subset_closedBall ht hp)
    rw [← he, UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos]
    exact hy
  have hComp (t : ℝ) (ht : t ≤ 2*r) : IsCompact (UpperHalfPlane.ofComplex '' closedBall (x : ℂ) t) := by
    apply (isCompact_closedBall _ _).image_of_continuousOn
    intro p hp
    obtain ⟨y,hy,rfl⟩ := h2 (closedBall_subset_closedBall ht hp)
    exact (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) y.im_pos).continuousAt.continuousWithinAt
  let C := UpperHalfPlane.ofComplex '' closedBall (x : ℂ) (2*r)
  let K := OrbitSurface.projection Γ '' (UpperHalfPlane.ofComplex '' closedBall (x : ℂ) (r/2))
  let V := OrbitSurface.projection Γ '' (UpperHalfPlane.coe ⁻¹' ball (x : ℂ) r)
  have hCcomp : IsCompact (OrbitSurface.projection Γ '' C) :=
    (hComp _ le_rfl).image (OrbitSurface.continuous_projection Γ)
  have hSupp : Function.support v ⊆ OrbitSurface.projection Γ '' C := by
    intro q hq
    have hqA : q ∈ A := by
      by_contra hn
      exact hq (by simp [v,hn])
    obtain ⟨y,hy,rfl⟩ := hqA
    have hY : (y : ℂ) ∈ closedBall (x : ℂ) (2*r) := by
      by_contra hn
      have hDist : 2*r ≤ dist (y : ℂ) (x : ℂ) := (not_le.mp hn).le
      exact hq ((hvB y hy).trans (b.zero_of_le_dist hDist))
    refine ⟨y,⟨(y : ℂ),hY,?_⟩,rfl⟩
    exact UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos
  have hTs : tsupport v ⊆ OrbitSurface.projection Γ '' C :=
    closure_minimal hSupp hCcomp.isClosed
  have hCompactSupport : HasCompactSupport v := hCcomp.of_isClosed_subset isClosed_closure hTs
  have hv : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ v) (z : ℂ) := by
    intro z
    by_cases hz : OrbitSurface.projection Γ z ∈ A
    · obtain ⟨y,hy,he⟩ := hz
      obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ z y).mp he.symm
      let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
      have hg : 0 < g.val.det := by simp [g]
      have hC : ContDiffAt ℂ (⊤ : ENat) (moebiusComplex g) (z : ℂ) :=
        (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
      have hY : moebiusComplex g (z : ℂ) = (y : ℂ) := by
        change ((g • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) = (y : ℂ)
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
        exact congrArg UpperHalfPlane.coe hγ
      have hLoc := hF y hy
      rw [← hY] at hLoc
      exact (hLoc.comp (z : ℂ) (hC.restrict_scalars ℝ)).congr_of_eventuallyEq
        (realComplexLift_deck_neighborhood Γ v γ z).symm
    · have hzC : OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' C := by
        rintro ⟨w,⟨p,hp,rfl⟩,hw⟩
        exact hz ⟨UpperHalfPlane.ofComplex p,hC _ le_rfl p hp,hw⟩
      have hN : OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' C)ᶜ ∈ 𝓝 z :=
        (OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds
          (hCcomp.isClosed.isOpen_compl.mem_nhds hzC)
      have hEq : realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := by
        filter_upwards [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hN] with p hp
        obtain ⟨w,hw,rfl⟩ := hp
        have hz : v (OrbitSurface.projection Γ w) = 0 := by
          by_contra h
          exact hw (hSupp h)
        exact (realComplexLift_projection Γ v w).trans hz
      exact (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat) (fun _ : ℂ => (0 : ℝ)) (z : ℂ)).congr_of_eventuallyEq hEq
  have hKc : IsCompact K := (hComp _ (by linarith only [hr])).image (OrbitSurface.continuous_projection Γ)
  have hKo : OrbitSurface.projection Γ x ∈ interior K := by
    let P := OrbitSurface.projection Γ '' (UpperHalfPlane.coe ⁻¹' ball (x : ℂ) (r/2))
    have hP : IsOpen P := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
    have hPx : OrbitSurface.projection Γ x ∈ P := ⟨x,mem_ball_self (half_pos hr),rfl⟩
    have hPS : P ⊆ K := by
      rintro p ⟨y,hy,rfl⟩
      refine ⟨y,⟨(y : ℂ),ball_subset_closedBall hy,?_⟩,rfl⟩
      exact UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos
    have hPx' : OrbitSurface.projection Γ x ∈ interior P := by rwa [hP.interior_eq]
    exact interior_mono hPS hPx'
  have hVO : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
  have hKV : K ⊆ V := by
    rintro p ⟨w,⟨y,hy,rfl⟩,rfl⟩
    have hyPos : 0 < y.im := by
      obtain ⟨w,_,rfl⟩ := h2 (closedBall_subset_closedBall (by linarith only [hr]) hy)
      exact w.im_pos
    refine ⟨UpperHalfPlane.ofComplex y,?_ ,rfl⟩
    change (UpperHalfPlane.ofComplex y : ℂ) ∈ ball (x : ℂ) r
    rw [congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hyPos)]
    exact closedBall_subset_ball (half_lt_self hr) hy
  have hOne : EqOn v (fun _ => 1) V := by
    rintro p ⟨y,hy,rfl⟩
    have hyB : y ∈ B := by
      obtain ⟨w,hw,he⟩ := h2 (closedBall_subset_closedBall (by linarith only [hr]) (ball_subset_closedBall hy))
      exact UpperHalfPlane.coe_injective he ▸ hw
    exact (hvB y hyB).trans (b.one_of_mem_closedBall (ball_subset_closedBall hy))
  have hv₀ (q : OrbitSurface Γ) : 0 ≤ v q := by
    by_cases hq : q ∈ A
    · simpa only [v, Set.piecewise_eq_of_mem A _ _ hq] using b.nonneg (x := (j q : ℂ))
    · simp [v, hq]
  exact ⟨K,v,hKc,hKo,hv,hCompactSupport,hv₀,V,hVO,hKV,hOne⟩

/-- The original C¹ capacity cutoff follows from the smooth construction. -/
theorem actual_native_compact_neighborhood_cutoff
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : OrbitSurface Γ) :
    ∃ (K : Set (OrbitSurface Γ)) (v : OrbitSurface Γ → ℝ),
      IsCompact K ∧ o ∈ interior K ∧
      (∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) ∧ HasCompactSupport v ∧
      ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ K ⊆ V ∧ EqOn v (fun _ => 1) V := by
  obtain ⟨K, v, hK, ho, hv, hSupport, _, hOne⟩ :=
    actual_native_smooth_compact_neighborhood_cutoff Γ o
  exact ⟨K, v, hK, ho, fun z => (hv z).of_le (by norm_num), hSupport, hOne⟩

/-- Every smooth compactly supported test has finite native Dirichlet
energy, with its derivative also supported in its true compact support. -/
theorem actual_smooth_test_dirichlet_energy_lt_top
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (v : OrbitSurface Γ → ℝ) (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ))
    (hSupp : HasCompactSupport v) :
    smoothTestDirichletEnergy Γ v hv < ⊤ := by
  let d := smoothTestDirichletDensity Γ v hv
  let A := OrbitSurface.area Γ
  have hC : Continuous d := smoothTestDirichletDensity_continuous Γ v hv
  have hTs : Function.support d ⊆ tsupport v := by
    intro q hq
    by_contra hn
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
    have hN : OrbitSurface.projection Γ ⁻¹' (tsupport v)ᶜ ∈ 𝓝 z :=
      (OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hn)
    have hEq : realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := by
      filter_upwards [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hN] with p hp
      obtain ⟨w,hw,rfl⟩ := hp
      have hz : v (OrbitSurface.projection Γ w) = 0 := by
        by_contra h
        exact hw (subset_closure h)
      exact (realComplexLift_projection Γ v w).trans hz
    have hF : fderiv ℝ (realComplexLift Γ v) (z : ℂ) = 0 := by
      rw [hEq.fderiv_eq]
      exact (hasFDerivAt_const (0 : ℝ) (z : ℂ)).fderiv
    apply hq
    change smoothTestDirichletDensity Γ v hv (OrbitSurface.projection Γ z) = 0
    rw [smoothTestDirichletDensity_projection]
    simp [complexGradientDensity,hF]
  have hSuppD : HasCompactSupport d :=
    hSupp.of_isClosed_subset isClosed_closure (closure_minimal hTs isClosed_closure)
  have hI : Integrable d A := hC.integrable_of_hasCompactSupport hSuppD
  change (∫⁻ q, ENNReal.ofReal (d q) ∂A) < ⊤
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall (smoothTestDirichletDensity_nonneg Γ v hv))]
  exact ENNReal.ofReal_lt_top

/-- A genuine compact neighborhood of any original point has finite
native capacity, witnessed by an actual local smooth cutoff. -/
theorem actual_native_exists_compact_neighborhood_finite_capacity
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : OrbitSurface Γ) :
    ∃ K : Set (OrbitSurface Γ), IsCompact K ∧ o ∈ interior K ∧ nativeSmoothDirichletCapacity Γ K < ⊤ := by
  obtain ⟨K,v,hK,ho,hv,hS,hOne⟩ := actual_native_compact_neighborhood_cutoff Γ o
  refine ⟨K,hK,ho,?_⟩
  have hle : nativeSmoothDirichletCapacity Γ K ≤ smoothTestDirichletEnergy Γ v hv := by
    unfold nativeSmoothDirichletCapacity
    apply iInf_le_of_le v
    apply iInf_le_of_le hv
    apply iInf_le_of_le hS
    exact iInf_le _ hOne
  exact hle.trans_lt (actual_smooth_test_dirichlet_energy_lt_top Γ v hv hS)

end WP.V5.Local.ConformalWitness.AnchoredHull
