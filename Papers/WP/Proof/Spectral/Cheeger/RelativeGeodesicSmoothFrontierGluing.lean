import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSignedLevelGluing
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularCheeger
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPhysicalSignedFrontier

/-! Recover a global signed defining function from local equations on the
physical cut, then read its compact regular level in the original carrier. -/

noncomputable section
set_option autoImplicit false

open Filter Set SignType
open scoped ContDiff MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel Axial PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)
open WP.External.Classical WP.V5.Task2.CriticalMoving

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- Local signed equations on the original ambient surface around its
actual relative interface. The zero and sign are read on the cut itself. -/
def HasLocalSmoothFrontier (A : Set (Space Γ C)) : Prop :=
  ∀ x ∈ frontier A, ∃ O : Set (OrbitSurface Γ), IsOpen O ∧ x.val ∈ O ∧
    ∃ g : OrbitSurface Γ → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) (⊤ : ℕ∞) g O ∧
      (∀ y : Space Γ C, y.val ∈ O → (0 < g y.val ↔ y ∈ A) ∧
        (g y.val = 0 ↔ y ∈ frontier A)) ∧
      ∀ w : ℍ, w ∈ interior C → OrbitSurface.projection Γ w ∈ O →
        g (OrbitSurface.projection Γ w) = 0 →
        fderiv ℝ (g ∘ OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) (w : ℂ) ≠ 0

private theorem actual_orbit_projection_real_contMDiff
    (x : ℂ) (hx : 0 < x.im) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) x := by
  have h := (OrbitSurface.analytic_projection Γ (UpperHalfPlane.ofComplex x)).comp x
    (UpperHalfPlane.contMDiffAt_ofComplex hx)
  exact (real_contMDiffAt_of_complex h).of_le le_top

/-- Construct a quotient-invariant global smooth equation from all local
signed equations of the actual compact internal frontier. -/
theorem exists_global_smooth_frontier
    (hInv : Invariant Γ C) (hClosed : IsClosed C)
    {A : Set (Space Γ C)} (hA : IsOpen A)
    (hInt : frontier A ⊆ relativeInterior Γ C)
    (hLocal : HasLocalSmoothFrontier A) :
    ∃ u : Space Γ C → ℝ, ∃ φ : ℂ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) φ ActualPDE.upperHalfPlaneSet ∧
      (∀ w : ℍ, ∀ hw : w ∈ C, φ (w : ℂ) = u (restrictedProjection Γ C ⟨w, hw⟩)) ∧
      RegularRelativeLevel C φ 0 ∧ {x : Space Γ C | u x = 0} = frontier A := by
  classical
  let D := imageDomain Γ C
  let v : Space Γ C → OrbitSurface Γ := Subtype.val
  let d (y : OrbitSurface Γ) : ℝ :=
    if y ∈ v '' A then 1 else if y ∈ v '' frontier A then 0 else -1
  have hv : Function.Injective v := Subtype.val_injective
  have hMem (S : Set (Space Γ C)) (y : Space Γ C) : v y ∈ v '' S ↔ y ∈ S := by
    constructor
    · rintro ⟨z, hz, he⟩
      exact (hv he) ▸ hz
    · exact mem_image_of_mem _
  have hNo (y : Space Γ C) (hy : y ∈ A) : y ∉ frontier A := by
    rw [frontier, hA.interior_eq]
    exact fun h => h.2 hy
  have hdZero (y : Space Γ C) : d y.val = 0 ↔ y ∈ frontier A := by
    change d (v y) = 0 ↔ y ∈ frontier A
    dsimp only [d]
    rw [hMem, hMem]
    by_cases ha : y ∈ A
    · simp [ha, hNo y ha]
    · by_cases hb : y ∈ frontier A <;> simp [ha, hb]
  have hAll (x : OrbitSurface Γ) :
      ∃ O : Set (OrbitSurface Γ), IsOpen O ∧ x ∈ O ∧
        ∃ g : OrbitSurface Γ → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) (⊤ : ℕ∞) g O ∧
          (∀ y ∈ O, y ∈ D → sign (g y) = sign (d y)) ∧
          ∀ w : ℍ, w ∈ interior C → OrbitSurface.projection Γ w ∈ O →
            d (OrbitSurface.projection Γ w) = 0 →
            fderiv ℝ (g ∘ OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) (w : ℂ) ≠ 0 := by
    by_cases hx : x ∈ D
    · let a : Space Γ C := ⟨x, hx⟩
      by_cases hfa : a ∈ frontier A
      · obtain ⟨O, hO, hxO, g, hG, hSigns, hDiff⟩ := hLocal a hfa
        refine ⟨O, hO, hxO, g, hG, ?_, ?_⟩
        · intro y hy hD
          let b : Space Γ C := ⟨y, hD⟩
          change sign (g (v b)) = sign (d (v b))
          obtain ⟨hPos, hZero⟩ := hSigns b hy
          dsimp only [d]
          rw [hMem, hMem]
          by_cases hb : b ∈ A
          · simp [hb]
            exact sign_pos (hPos.mpr hb)
          · by_cases hfb : b ∈ frontier A
            · simp [hb, hfb]
              exact hZero.mpr hfb
            · have he := lt_of_le_of_ne (le_of_not_gt (fun h => hb (hPos.mp h)))
                (fun h => hfb (hZero.mp h))
              simp [hb, hfb]
              exact sign_neg he
        · intro w hw hwO hz
          have hwD : OrbitSurface.projection Γ w ∈ D := ⟨w, interior_subset hw, rfl⟩
          let b : Space Γ C := ⟨OrbitSurface.projection Γ w, hwD⟩
          exact hDiff w hw hwO ((hSigns b hwO).2.mpr ((hdZero b).mp hz))
      · by_cases ha : a ∈ A
        · obtain ⟨O, hO, he⟩ := (isOpen_induced_iff (f := v)).mp hA
          have haO : x ∈ O := show a ∈ v ⁻¹' O from he.symm ▸ ha
          refine ⟨O, hO, haO, fun _ => 1, contMDiffOn_const, ?_, ?_⟩
          · intro y hy hyD
            let b : Space Γ C := ⟨y, hyD⟩
            have hb : b ∈ A := he ▸ hy
            change sign (1 : ℝ) = sign (d (v b))
            dsimp only [d]
            simp only [hMem, hb, ite_true]
          · intro w hw hwO hd
            have hwD : OrbitSurface.projection Γ w ∈ D := ⟨w, interior_subset hw, rfl⟩
            let b : Space Γ C := ⟨OrbitSurface.projection Γ w, hwD⟩
            exact (hNo b (he ▸ hwO) ((hdZero b).mp hd)).elim
        · have haC : a ∈ (closure A)ᶜ := fun h => hfa ⟨h, fun hi => ha (interior_subset hi)⟩
          have hOpen : IsOpen ((closure A)ᶜ) := isClosed_closure.isOpen_compl
          obtain ⟨O, hO, he⟩ := (isOpen_induced_iff (f := v)).mp hOpen
          have haO : x ∈ O := show a ∈ v ⁻¹' O from he.symm ▸ haC
          refine ⟨O, hO, haO, fun _ => -1, contMDiffOn_const, ?_, ?_⟩
          · intro y hy hyD
            let b : Space Γ C := ⟨y, hyD⟩
            have hb : b ∈ (closure A)ᶜ := he ▸ hy
            change sign (-1 : ℝ) = sign (d (v b))
            dsimp only [d]
            rw [hMem, hMem]
            have hNA : b ∉ A := fun hh => hb (subset_closure hh)
            have hNF : b ∉ frontier A := fun hh => hb (frontier_subset_closure hh)
            simp [hNA, hNF]
          · intro w hw hwO hd
            have hwD : OrbitSurface.projection Γ w ∈ D := ⟨w, interior_subset hw, rfl⟩
            let b : Space Γ C := ⟨OrbitSurface.projection Γ w, hwD⟩
            have hb : b ∈ (closure A)ᶜ := he ▸ hwO
            exact (hb (frontier_subset_closure ((hdZero b).mp hd))).elim
    · refine ⟨Dᶜ, (imageDomain_closed Γ C hInv hClosed).isOpen_compl, hx, fun _ => 1,
        contMDiffOn_const, ?_, ?_⟩
      · exact fun _ hy hD => (hy hD).elim
      · exact fun w hw hwO _ => (hwO ⟨w, interior_subset hw, rfl⟩).elim
  choose O hO hCenter g hg hSign hReg using hAll
  let P := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' interior C
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  have hPV : MapsTo P V D := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, interior_subset hw, congrArg (OrbitSurface.projection Γ) (UpperHalfPlane.ofComplex_apply w).symm⟩
  have hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) P V := by
    rintro _ ⟨w, _, rfl⟩
    exact (actual_orbit_projection_real_contMDiff (Γ := Γ) _ w.im_pos).contMDiffWithinAt
  obtain ⟨f, hf, hsf, hdf⟩ := exists_smooth_glued_signed_level 𝓘(ℝ, ℂ) O hO
    (fun y _ => mem_iUnion.mpr ⟨y, hCenter y⟩) g hg D d hSign P V hV hPV hp
      (by
        rintro i _ ⟨w, hwV, rfl⟩ h1 h2
        simp only [P, Function.comp_apply, UpperHalfPlane.ofComplex_apply] at h1 h2
        exact hReg i w hwV h1 h2)
  let u := f ∘ v
  let φ := f ∘ P
  have hFiber : {x : Space Γ C | u x = 0} = frontier A := by
    ext x
    change f (v x) = 0 ↔ x ∈ frontier A
    calc
      f (v x) = 0 ↔ sign (f (v x)) = 0 := sign_eq_zero_iff.symm
      _ ↔ sign (d (v x)) = 0 := by rw [hsf _ x.property]
      _ ↔ x ∈ frontier A := sign_eq_zero_iff.trans (hdZero x)
  have hRead (w : ℍ) (hw : w ∈ C) : φ (w : ℂ) = u (restrictedProjection Γ C ⟨w, hw⟩) := by
    simp [φ, P, u, v]
  have hZeroD (w : ℍ) (hw : w ∈ C) (hzero : φ (w : ℂ) = 0) :
      w ∈ interior C ∧ d (OrbitSurface.projection Γ w) = 0 := by
    have hx : restrictedProjection Γ C ⟨w, hw⟩ ∈ frontier A := by
      rw [← hFiber]
      exact (hRead w hw).symm.trans hzero
    have hProjInt := hInt hx
    rw [← preimage_interior Γ C hInv]
    exact ⟨hProjInt, (hdZero _).mpr hx⟩
  refine ⟨u, φ, ?_, hRead, ⟨?_, ?_⟩, hFiber⟩
  · intro x hx
    exact ((hf.contMDiffAt.comp x (actual_orbit_projection_real_contMDiff x hx)).contDiffAt).contDiffWithinAt
  · intro w hw hz
    obtain ⟨hwI, hD0⟩ := hZeroD w hw hz
    exact hdf (w : ℂ) ⟨w, hwI, rfl⟩ (by simpa [P] using hD0)
  · intro w hw hz
    exact (hw.2 (hZeroD w (hClosed.frontier_subset hw) hz).1).elim

/-- Apply compact regular-level classification to a physical rounded
frontier given by its local smooth signed equations. -/
theorem finiteCut_smoothInternalCut_of_local_smooth_frontier
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    {A : Set (Space (pieceGroup Δ F z) (pieceDomain Δ F z))}
    (hA : IsOpen A) (hReg : interior (closure A) = A)
    (hCompact : IsCompact (frontier A))
    (hInt : frontier A ⊆ relativeInterior (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLocal : HasLocalSmoothFrontier A) :
    SmoothInternalCut (pieceGroup Δ F z) (pieceDomain Δ F z) A := by
  obtain ⟨u, φ, hSmooth, hu, hRegular, hZero⟩ := exists_global_smooth_frontier
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hA hInt hLocal
  apply smoothInternalCut_of_compact_regular_frontier Δ hf F hs hd z hz hLevels
    hA hReg hCompact hInt u φ hSmooth _ hRegular hZero
  intro w hw
  rw [hu w hw]
  exact congrArg u (Subtype.ext
    (finiteCutQuotientSurface_project_value Δ hf F hs hd z hz w hw).symm)

/-- An actual signed equation on one lifted sheet descends to the quotient.
Its regularity on any other lift follows by an actual deck transformation. -/
theorem hasLocalSmoothFrontier_of_physical_signed_neighborhoods
    {A : Set (Space Γ C)}
    (hA : ∀ x ∈ frontier A, PhysicalSignedFrontierNeighborhood Γ C A x) :
    HasLocalSmoothFrontier A := by
  intro x hx
  obtain ⟨U, z, φ, hU, _, hz, hzq, _, hφ⟩ := hA x hx
  let π := OrbitSurface.projection Γ
  let l := OrbitSurface.localInverse Γ z
  let O := l.source ∩ l ⁻¹' U
  let g (y : OrbitSurface Γ) := φ (l y : ℂ)
  have hzsource : π z ∈ l.source :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hzlift : l (π z) = z :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.localInverseAt_apply_self
  have hO : IsOpen O := l.isOpen_inter_preimage hU
  have hπlift (y : OrbitSurface Γ) (hy : y ∈ O) : π (l y) = y := by
    simpa only [l, OrbitSurface.localInverse_symm] using l.left_inv hy.1
  have huSmooth (u : ℍ) (hu : u ∈ U) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (⊤ : ℕ∞) (fun v : ℍ => φ (v : ℂ)) u :=
    (hφ u hu).1.contMDiffAt.comp u
      ((real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe u)).of_le le_top)
  have hgAt (y : OrbitSurface Γ) (hy : y ∈ O) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (⊤ : ℕ∞) g y :=
    (huSmooth (l y) hy.2).comp y
      ((real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ z hy.1)).of_le le_top)
  refine ⟨O, hO, ?_, g, fun y hy => (hgAt y hy).contMDiffWithinAt, ?_, ?_⟩
  · rw [← hzq]
    refine ⟨hzsource, ?_⟩
    change l (π z) ∈ U
    rwa [hzlift]
  · intro y hy
    have hMem (D : Set (Space Γ C)) : π (l y.val) ∈ Subtype.val '' D ↔ y ∈ D := by
      rw [hπlift y.val hy]
      constructor
      · rintro ⟨a, ha, he⟩
        exact (Subtype.ext he : a = y) ▸ ha
      · exact mem_image_of_mem _
    have hφy := hφ (l y.val) hy.2
    exact ⟨hφy.2.1.trans (hMem A), hφy.2.2.1.trans (hMem (frontier A))⟩
  · intro w _ hw h0
    let u := l (π w)
    have hu : u ∈ U := hw.2
    have hut : u ∈ l.target := l.map_source hw.1
    have h0u : φ (u : ℂ) = 0 := h0
    have hNonzero := (hφ u hu).2.2.2 h0u
    have he : π u = π w := hπlift _ hw
    obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ u w).mp he
    let P := π ∘ UpperHalfPlane.ofComplex
    let q (v : ℂ) := (γ • UpperHalfPlane.ofComplex v : ℍ).coe
    have hq : q (u : ℂ) = (w : ℂ) := by
      dsimp [q]
      rw [UpperHalfPlane.ofComplex_apply, hγ]
    have hqdiff : DifferentiableAt ℝ q (u : ℂ) := by
      have hAct : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ => γ • z)
          (UpperHalfPlane.ofComplex (u : ℂ)) := by
        simpa only [UpperHalfPlane.ofComplex_apply] using OrbitSurface.analytic_action Γ γ u
      have hCoe : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ => (z : ℂ))
          (γ • UpperHalfPlane.ofComplex (u : ℂ)) := UpperHalfPlane.contMDiff_coe _
      have h := hCoe.comp (u : ℂ) (hAct.comp (u : ℂ)
        (UpperHalfPlane.contMDiffAt_ofComplex u.im_pos))
      exact ((real_contMDiffAt_of_complex h).of_le (by simp : (1 : ℕ∞ω) ≤ ω)).contDiffAt.differentiableAt
        (by simp)
    have hgdiff : DifferentiableAt ℝ (g ∘ P) (w : ℂ) := by
      have hgP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (⊤ : ℕ∞) g (P (w : ℂ)) := by
        simpa only [P, Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hgAt (π w) hw
      exact (hgP.comp (w : ℂ) (actual_orbit_projection_real_contMDiff _ w.im_pos)).contDiffAt.differentiableAt
        (by simp)
    have hqEq : (g ∘ P) ∘ q =ᶠ[𝓝 (u : ℂ)] φ := by
      have hCont := (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω)) u.im_pos).continuousAt
      have hTendsto : Tendsto UpperHalfPlane.ofComplex (𝓝 (u : ℂ)) (𝓝 u) := by
        simpa only [UpperHalfPlane.ofComplex_apply] using hCont.tendsto
      have hNear := hTendsto.eventually (l.open_target.mem_nhds hut)
      have hUpper : ∀ᶠ v : ℂ in 𝓝 (u : ℂ), 0 < v.im :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds u.im_pos
      filter_upwards [hNear, hUpper] with v hv hV
      change φ (l (π (UpperHalfPlane.ofComplex (q v))) : ℂ) = φ v
      have hInv : l (π (UpperHalfPlane.ofComplex v)) = UpperHalfPlane.ofComplex v := by
        simpa only [l, OrbitSurface.localInverse_symm] using l.right_inv hv
      dsimp only [q]
      have hDeck : π (γ • UpperHalfPlane.ofComplex v) = π (UpperHalfPlane.ofComplex v) :=
        OrbitSurface.projection_smul Γ γ _
      rw [UpperHalfPlane.ofComplex_apply, hDeck, hInv, UpperHalfPlane.ofComplex_apply_of_im_pos hV]
    change fderiv ℝ (g ∘ P) (w : ℂ) ≠ 0
    intro hBad
    have hgd : DifferentiableAt ℝ (g ∘ P) (q (u : ℂ)) := hq.symm ▸ hgdiff
    have hComp : fderiv ℝ ((g ∘ P) ∘ q) (u : ℂ) = 0 := by
      rw [fderiv_comp _ hgd hqdiff, hq, hBad]
      simp
    exact hNonzero (hqEq.fderiv_eq.symm.trans hComp)

end WP.Spectral.RelativeGeodesic
