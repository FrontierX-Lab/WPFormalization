import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothOriginalAnnulusLift

/-! A single smooth global cover lift of the ambient cut motion. It is
written in the original logarithmic-height chart, with exact deck
commutation and pointwise support. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Function Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

private def originalLogHeightCoordinates (z : ℍ) : ℝ × ℝ := (z.re,Real.log z.im)

private theorem logHeightPoint_originalLogHeightCoordinates (z : ℍ) :
    logHeightPoint (originalLogHeightCoordinates z).2 (originalLogHeightCoordinates z).1 = z := by
  apply UpperHalfPlane.ext_re_im
  · rfl
  · exact Real.exp_log z.im_pos

/-- The actual lift of the ambient original isotopy, defined for all real
motion times and in the global original log-height coordinates. It
fixes every lift of a point held fixed by the given ambient motion. -/
theorem CompactCutIsotopy.exists_actual_smooth_ambient_lift (A : CompactCutIsotopy Γ C) :
    let e (z : ℍ) := (z.re,Real.log z.im)
    ∃ L : C(ℝ × (ℝ × ℝ),ℍ), ContDiff ℝ ∞ (fun p => (L p : ℂ)) ∧
      (∀ t z, OrbitSurface.projection Γ (L (t,e z)) = A.map t (OrbitSurface.projection Γ z)) ∧
      (∀ z, L (0,e z) = z) ∧
      (∀ (a : Γ) t z, L (t,e (a • z)) = a • L (t,e z)) ∧
      ∀ z, (∀ t, A.map t (OrbitSurface.projection Γ z) = OrbitSurface.projection Γ z) →
        ∀ t, L (t,e z) = z := by
  let π := OrbitSurface.projection Γ
  let e := originalLogHeightCoordinates
  let Q (w : ℝ × ℝ) := logHeightPoint w.2 w.1
  have hQE (z : ℍ) : Q (e z) = z := logHeightPoint_originalLogHeightCoordinates z
  have hQComplex : ContDiff ℝ ∞ (fun p => (Q p : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd))
  have hQc : Continuous Q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hQComplex.continuous
  have hQ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) Q := by
    intro p
    have hUp := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex (Q p).im_pos)).of_le
      (show (⊤ : ℕ∞) ≤ ω from le_top)
    convert hUp.comp p hQComplex.contMDiff.contMDiffAt using 1
    funext w
    exact (UpperHalfPlane.ofComplex_apply (Q w)).symm
  have hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) π := fun z =>
    (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ z)).of_le le_top
  let p : C(ℝ × (ℝ × ℝ),OrbitSurface Γ) :=
    ⟨fun w => A.map w.1 (π (Q w.2)),A.smooth.continuous.comp
      (continuous_fst.prodMk ((OrbitSurface.continuous_projection Γ).comp (hQc.comp continuous_snd)))⟩
  have hp : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) p :=
    A.smooth.comp (contDiff_fst.contMDiff.prodMk (hπ.comp (hQ.comp contDiff_snd.contMDiff)))
  let z₀ := Q (0,0)
  have hz₀ : π z₀ = p (0,(0,0)) := by
    change π z₀ = A.map 0 (π z₀)
    rw [A.start,Homeomorph.refl_apply]
    rfl
  let _ : ContractibleSpace (Set.univ : Set (ℝ × (ℝ × ℝ))) :=
    (convex_univ : Convex ℝ (Set.univ : Set (ℝ × (ℝ × ℝ)))).contractibleSpace ⟨(0,(0,0)),Set.mem_univ _⟩
  let _ : ContractibleSpace (ℝ × (ℝ × ℝ)) := (Homeomorph.Set.univ (ℝ × (ℝ × ℝ))).symm.contractibleSpace
  obtain ⟨U,⟨hU0,hUproj⟩,_⟩ := (OrbitSurface.projection_isCoveringMap Γ).existsUnique_continuousMap_lifts
    p ((0,(0,0)) : ℝ × (ℝ × ℝ)) z₀ hz₀
  have hU (w : ℝ × (ℝ × ℝ)) : π (U w) = p w := congrFun hUproj w
  have hUSmooth : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) U := by
    intro x
    let a := U x
    let loc := OrbitSurface.localInverse Γ a
    have hA : a ∈ loc.target :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
    have hI : π a ∈ loc.source := by
      simpa only [loc,OrbitSurface.localInverse_symm] using loc.map_target hA
    have hLoc := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hI)).of_le
      (show (⊤ : ℕ∞) ≤ ω from le_top)
    have hPi : π a = p x := hU x
    rw [hPi] at hLoc
    apply (hLoc.comp x (hp x)).congr_of_eventuallyEq
    filter_upwards [U.continuous.continuousAt (loc.open_target.mem_nhds hA)] with y hy
    change U y = loc (p y)
    rw [← hU]
    simpa only [loc,OrbitSurface.localInverse_symm] using (loc.right_inv hy).symm
  have hCoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ((↑) : ℍ → ℂ) :=
    fun z => (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe z)).of_le le_top
  have hUCoords (t : ℝ) (z : ℍ) : π (U (t,e z)) = A.map t (π z) := by
    rw [hU]
    change A.map t (π (Q (e z))) = _
    rw [hQE]
  have hZeroAll (w : ℝ × ℝ) : U (0,w) = Q w := by
    let Z (w : ℝ × ℝ) := U (0,w)
    have hP : π ∘ Z = π ∘ Q := by
      funext w
      change π (U (0,w)) = π (Q w)
      rw [hU]
      change A.map 0 (π (Q w)) = _
      rw [A.start,Homeomorph.refl_apply]
      rfl
    exact congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (U.continuous.comp (continuous_const.prodMk continuous_id)) hQc hP (0,0) hU0) w
  have hZero (z : ℍ) : U (0,e z) = z := (hZeroAll (e z)).trans (hQE z)
  refine ⟨U,(hCoe.comp hUSmooth).contDiff,hUCoords,hZero,?_,?_⟩
  · intro a t z
    let F (s : ℝ) := U (s,e (a • z))
    let G (s : ℝ) := a • U (s,e z)
    have hProj : π ∘ F = π ∘ G := by
      funext s
      change π (U (s,e (a • z))) = π (a • U (s,e z))
      rw [hUCoords]
      exact (congrArg (A.map s) (OrbitSurface.projection_smul Γ a z)).trans
        ((OrbitSurface.projection_smul Γ a (U (s,e z))).trans (hUCoords s z)).symm
    have hStart : F 0 = G 0 := by
      change U (0,e (a • z)) = a • U (0,e z)
      rw [hZero,hZero]
    exact congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (U.continuous.comp (continuous_id.prodMk continuous_const))
      (continuous_const_smul a |>.comp (U.continuous.comp (continuous_id.prodMk continuous_const)))
      hProj 0 hStart) t
  · intro z hFix t
    let F (s : ℝ) := U (s,e z)
    let G (_ : ℝ) := z
    have hProj : π ∘ F = π ∘ G := funext fun s => (hUCoords s z).trans (hFix s)
    exact congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (U.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const hProj 0 (hZero z)) t

end WP.Spectral.RelativeGeodesic
