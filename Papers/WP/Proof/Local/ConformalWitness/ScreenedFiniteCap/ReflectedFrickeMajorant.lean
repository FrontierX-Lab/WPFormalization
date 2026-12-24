import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeSaturation
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeRetainedRadius

/-! The sum of the two genuine rooted Fricke counts descends to the
unframed physical ball. It supplies an upper bound on saturated hits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Metric MeasureTheory Filter
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WindowGroup WP.V5.Local.BallBorel
open WP.V5.Local.Statements WP.V5.Stage1 WP.V5.MeasuredGeometry
open WP.External.HyperbolicPacking

theorem reflection_displacement (a : PSL2) :
    displacement (reflectingPSL a) = displacement a := by
  let E := verticalReflectIsometry
  have hI : E UpperHalfPlane.I = UpperHalfPlane.I := verticalReflectIsometry_fixes_root
  have hI' : E.symm UpperHalfPlane.I = UpperHalfPlane.I := by
    apply E.injective
    rw [E.apply_symm_apply,hI]
  have h := congrArg (fun e : DeckIsometry => e UpperHalfPlane.I)
    (reflectingPSL_toIsometry a)
  change reflectingPSL a • UpperHalfPlane.I = E (a • E.symm UpperHalfPlane.I) at h
  rw [hI'] at h
  change dist UpperHalfPlane.I (reflectingPSL a • UpperHalfPlane.I) = _
  rw [h]
  calc
    _ = dist (E UpperHalfPlane.I) (E (a • UpperHalfPlane.I)) := by rw [hI]
    _ = _ := E.dist_eq _ _

private theorem reflected_window_atoms (Γ : SurfaceGroup) (n : ℕ) :
    ((actualFullWindow (reflectedSurface Γ) n).atoms : Set PSL2) =
      reflectingPSL '' ((actualFullWindow Γ n).atoms : Set PSL2) := by
  ext a
  simp only [mem_image,Finset.mem_coe,mem_actualFullWindow]
  constructor
  · rintro ⟨ha,hD⟩
    refine ⟨reflectingPSL a,?_,reflectingPSL_involutive a⟩
    exact ⟨ha,by rwa [reflection_displacement]⟩
  · rintro ⟨b,⟨hb,hD⟩,rfl⟩
    refine ⟨?_,by rwa [reflection_displacement]⟩
    change reflectingPSL (reflectingPSL b) ∈ Γ.val.group
    rwa [reflectingPSL_involutive]

/-- Reflecting the actual full window commutes with generating its same
literal native holonomy subgroup. -/
theorem reflectedSurface_fullWindowSurface (Γ : SurfaceGroup) (n : ℕ) :
    fullWindowSurface (reflectedSurface Γ) n = reflectedSurface (fullWindowSurface Γ n) := by
  apply Subtype.ext
  apply states_eq_of_groups_eq
  change Subgroup.closure ((actualFullWindow (reflectedSurface Γ) n).atoms : Set PSL2) =
    (Subgroup.closure ((actualFullWindow Γ n).atoms : Set PSL2)).comap reflectingPSL
  rw [reflected_window_atoms,←MonoidHom.map_closure]
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    change reflectingPSL (reflectingPSL b) ∈ Subgroup.closure _
    rwa [reflectingPSL_involutive]
  · intro ha
    exact ⟨reflectingPSL a,ha,reflectingPSL_involutive a⟩

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

/-- Upper envelope formed with the two actually available markings. -/
def reflectedFrickeRootMajorant (k : ℕ) (d L t B : ℝ) (Γ : SurfaceGroup) : ℕ :=
  rootFrickeScreenedWaistCount S Z σ k d L t B Γ +
    rootFrickeScreenedWaistCount S Z σ k d L t B (reflectedSurface Γ)

private theorem reflectedFrickeRootMajorant_reflect (k : ℕ) (d L t B : ℝ) (Γ : SurfaceGroup) :
    reflectedFrickeRootMajorant S Z σ k d L t B (reflectedSurface Γ) =
      reflectedFrickeRootMajorant S Z σ k d L t B Γ := by
  unfold reflectedFrickeRootMajorant
  rw [reflectedSurface_involutive,add_comm]

private theorem rooted_fricke_count_eq_of_psl_pointed
    (k : ℕ) (d L t B : ℝ) {Γ Δ : SurfaceGroup}
    (g : PSL2) (h : IsometricDeckConjugacy Γ Δ (pslToIsometryHom g))
    (hI : pslToIsometryHom g UpperHalfPlane.I = UpperHalfPlane.I) :
    rootFrickeScreenedWaistCount S Z σ k d L t B Γ =
      rootFrickeScreenedWaistCount S Z σ k d L t B Δ := by
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lΔ := CoherentLift.classicalLift Δ.val.group Δ.property.2
  apply rootFrickeScreenedWaistCount_eq_of_fixed_pointed_conjugacy S Z σ k d L t B
    ?_ h hI l lΔ
  intro G H hG
  rw [psl_conjugate_surface_eq_reframed g hG]
  exact (groupInFrickeScreen_reframed_iff S Z σ G g⁻¹).symm

private theorem reflectedFrickeRootMajorant_eq_of_psl_pointed
    (k : ℕ) (d L t B : ℝ) {Γ Δ : SurfaceGroup}
    (g : PSL2) (h : IsometricDeckConjugacy Γ Δ (pslToIsometryHom g))
    (hI : pslToIsometryHom g UpperHalfPlane.I = UpperHalfPlane.I) :
    reflectedFrickeRootMajorant S Z σ k d L t B Γ =
      reflectedFrickeRootMajorant S Z σ k d L t B Δ := by
  let E := verticalReflectIsometry
  have h' : IsometricDeckConjugacy (reflectedSurface Γ) (reflectedSurface Δ)
      (E*(pslToIsometryHom g)*E⁻¹) := by
    have hG := compose_native_deck_conjugacy
      (isometricDeckConjugacy_symm (reflectedSurface_deck_conjugacy Γ)) h
    have hD := compose_native_deck_conjugacy hG (reflectedSurface_deck_conjugacy Δ)
    rwa [←mul_assoc] at hD
  have hEq := reflectingPSL_toIsometry g
  change pslToIsometryHom (reflectingPSL g) = E*(pslToIsometryHom g)*E⁻¹ at hEq
  have hI₀ : E UpperHalfPlane.I = UpperHalfPlane.I := verticalReflectIsometry_fixes_root
  have hI₁ : E.symm UpperHalfPlane.I = UpperHalfPlane.I := by
    apply E.injective
    rw [E.apply_symm_apply,hI₀]
  have hI' : pslToIsometryHom (reflectingPSL g) UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [hEq]
    change E ((pslToIsometryHom g) (E.symm UpperHalfPlane.I)) = _
    rw [hI₁,hI,hI₀]
  exact congrArg₂ Nat.add (rooted_fricke_count_eq_of_psl_pointed S Z σ k d L t B g h hI)
    (rooted_fricke_count_eq_of_psl_pointed S Z σ k d L t B (reflectingPSL g) (hEq.symm ▸ h') hI')

theorem reflectedFrickeRootMajorant_eq_of_pointed_isometry
    (k : ℕ) (d L t B : ℝ) {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (h : IsometricDeckConjugacy Γ Δ E) (hI : E UpperHalfPlane.I = UpperHalfPlane.I) :
    reflectedFrickeRootMajorant S Z σ k d L t B Γ =
      reflectedFrickeRootMajorant S Z σ k d L t B Δ := by
  obtain ⟨P,hP | hP⟩ := hyperbolic_isometry_eq_SL_or_reflection E E.isometry
  · let g : PSL2 := QuotientGroup.mk P
    have hE : E = pslToIsometryHom g := by
      apply IsometryEquiv.ext
      intro z
      exact hP z
    exact reflectedFrickeRootMajorant_eq_of_psl_pointed S Z σ k d L t B g (hE ▸ h) (hE ▸ hI)
  · let g : PSL2 := QuotientGroup.mk P
    have hE : E = pslToIsometryHom g * verticalReflectIsometry := by
      apply IsometryEquiv.ext
      intro z
      exact hP z
    have he : E*verticalReflectIsometry⁻¹ = pslToIsometryHom g := by
      rw [hE,mul_assoc,mul_inv_cancel,mul_one]
    have h' : IsometricDeckConjugacy (reflectedSurface Γ) Δ (pslToIsometryHom g) :=
      he ▸ compose_native_deck_conjugacy (isometricDeckConjugacy_symm (reflectedSurface_deck_conjugacy Γ)) h
    have hFix : pslToIsometryHom g UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [hE] at hI
      change pslToIsometryHom g (verticalReflectIsometry UpperHalfPlane.I) = _ at hI
      rwa [verticalReflectIsometry_fixes_root] at hI
    exact (reflectedFrickeRootMajorant_reflect S Z σ k d L t B Γ).symm.trans
      (reflectedFrickeRootMajorant_eq_of_psl_pointed S Z σ k d L t B g h' hFix)

/-- The upper envelope of the two original marked counts is a bounded
Borel function of the unframed ball. The screen requires no separate
orientation-invariance assumption. -/
theorem reflected_fricke_root_majorant_has_Borel_ball_observable
    (C : QuotientClassicalGeometry)
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (k : ℕ) (d L t D : ℝ) (ht : 0 ≤ t) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (r : ℝ≥0) (hr : (r : ℝ) = D+L+2) :
    ∃ (M : ℕ) (F : CompactGHP → ℕ), Measurable F ∧ (∀ x, F x ≤ 2*M) ∧
      ∀ Γ, F (quotientBall C Γ r) = reflectedFrickeRootMajorant S Z σ k d L t (2*D+L) Γ := by
  obtain ⟨M,hM⟩ := uniform_rootFrickeScreenedWaistCount_bound S Z σ (2*D+L) (by positivity)
  have hF := measurable_rootFrickeScreenedWaistCount S Z σ b hb hσ k d L t (2*D+L)
  have hMeas : Measurable (reflectedFrickeRootMajorant S Z σ k d L t (2*D+L)) :=
    hF.add (hF.comp measurable_reflectedSurface)
  have hBound' (Γ : SurfaceGroup) :
      reflectedFrickeRootMajorant S Z σ k d L t (2*D+L) Γ ≤ 2*M := by
    calc
      _ ≤ M+M := add_le_add (hM k d L t Γ) (hM k d L t (reflectedSurface Γ))
      _ = 2*M := (two_mul M).symm
  refine ⟨M,boundedCount_factors_through_quotientBall C r (2*M) _ hMeas hBound' ?_⟩
  intro Γ Δ hQ
  let N := retainedCapWindow D L
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lΔ := CoherentLift.classicalLift Δ.val.group Δ.property.2
  have hN : (N : ℝ) < 2*(r : ℝ) := by
    rw [hr]
    exact retainedCapWindow_lt_twice_radius D L hD hL
  obtain ⟨E,hE,hConj⟩ := compact_quotientBall_recognizes_fullWindow C Γ Δ l lΔ r
    (by linarith only [hr,hD,hL]) N hN hQ
  have hWindow (G : SurfaceGroup) :
      reflectedFrickeRootMajorant S Z σ k d L t (2*D+L) G =
        reflectedFrickeRootMajorant S Z σ k d L t (2*D+L) (fullWindowSurface G N) := by
    let lG := CoherentLift.classicalLift G.val.group G.property.2
    let lJ := CoherentLift.classicalLift (reflectedSurface G).val.group (reflectedSurface G).property.2
    have hs := rooted_fricke_count_eq_short_window S Z σ G lG k d L t D ht hD hL hBound
    have hJ := rooted_fricke_count_eq_short_window S Z σ (reflectedSurface G) lJ
      k d L t D ht hD hL hBound
    rw [reflectedSurface_fullWindowSurface] at hJ
    exact congrArg₂ Nat.add hs hJ
  exact (hWindow Γ).trans ((reflectedFrickeRootMajorant_eq_of_pointed_isometry S Z σ k d L t
    (2*D+L) hConj hE).trans (hWindow Δ).symm)

theorem rootedFrickeCount_le_reflectedMajorant
    (k : ℕ) (d L t B : ℝ) (Γ : SurfaceGroup) :
    rootFrickeScreenedWaistCount S Z σ k d L t B Γ ≤
      reflectedFrickeRootMajorant S Z σ k d L t B Γ := Nat.le_add_right _ _

open WP.V5.Local.WPSource WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.External

universe v w

/-- The same WP window law transfers the reflection-invariant upper
envelope for a compact original Fricke screen. -/
theorem actual_wp_reflected_fricke_root_majorant_mean_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {Hgeo : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization Hgeo}
    {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {g n : ℕ} {hStable : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hStable) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
    (k : ℕ) (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto
      (fun j => ∫⁻ Γ, (reflectedFrickeRootMajorant reference.referencePeripheral Y τ k d L t
        (2*D+L) Γ : ℝ≥0∞) ∂(surfaceRootedWPLaw B (gs j) (ns j) (hs j))) atTop
      (𝓝 (∫⁻ Γ, (reflectedFrickeRootMajorant reference.referencePeripheral Y τ k d L t
        (2*D+L) Γ : ℝ≥0∞) ∂η)) := by
  obtain ⟨D,hD,hBound⟩ := compact_actual_fricke_screen_retained_bound reference Y τ
    hCompact k d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators reference
  let r : ℝ≥0 := ⟨D+L+2,by positivity⟩
  obtain ⟨M,F,hF,hM,hBall⟩ := reflected_fricke_root_majorant_has_Borel_ball_observable
    reference.referencePeripheral Y τ C b hb hτ k d L t D ht hD hL hBound r rfl
  let ν (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
  let (j : ℕ) : IsProbabilityMeasure (ν j) :=
    surfaceRootedWPLaw_isProbability B (gs j) (ns j) (hs j) (hpos j)
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (η.map Q) := Measure.isFiniteMeasure_map η Q
  let (j : ℕ) : IsFiniteMeasure ((ν j).map Q) := Measure.isFiniteMeasure_map (ν j) Q
  have hTV := hA.2 gs ns hs hpos hg hDensity r
  simp only [wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] at hTV
  have h := WP.V5.Local.ConformalWitness.BadCapMultiplicity.bounded_count_mean_tendsto_of_totalVariation
    F hF (2*M) hM (η.map Q) (fun j => (ν j).map Q) hTV
  have hF' : Measurable (fun b => (F b : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hF
  refine ⟨D,hD,?_⟩
  simpa only [lintegral_map hF' (measurable_quotientBall C r),Q,hBall] using h

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
