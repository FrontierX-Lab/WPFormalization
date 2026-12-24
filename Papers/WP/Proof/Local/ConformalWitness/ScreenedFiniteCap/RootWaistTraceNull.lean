import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameWaist
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceRootFibreArea

/-! The original area-rooting does not charge the trace of any actual
simple waist. The same remains true of the IRS in the original (20.1). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Metric MeasureTheory Filter
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FrameRight WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.Statements WP.V5.Stage1
open WP.V5.Local.ConformalWitness.Neighborhoods WP.V5.Local.WordGraphBorel
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External WP.External.HyperbolicPacking

private theorem measurableSet_nearby_waist_zero_radius (L : ℝ) :
    MeasurableSet {Γ : SurfaceGroup | 0 < nearbySimpleWaistCount 0 0 L Γ} :=
  measurableSet_lt measurable_const (measurable_nearbySimpleWaistCount 0 0 L)

private theorem surfaceFrameLaw_zero_radius_waist (Γ : CofiniteSurfaceGroup) (L : ℝ) :
    surfaceFrameLaw Γ {H : SurfaceGroup | 0 < nearbySimpleWaistCount 0 0 L H} = 0 := by
  let H := Γ.val
  let l := CoherentLift.classicalLift H.val.group H.property.2
  let := CoherentLift.lift_discrete (Deck H) l
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let := CoherentLift.lift_free (Deck H) l
  let := nativeMetric H
  let : Countable l.group := Countable.of_equiv (Deck H) l.equivalence.symm.toEquiv
  let : Countable (DeckGroup l.group) := Countable.of_equiv l.group (deckEquiv l.group).toEquiv
  let f (c : Classes.Primitive l.group) := (Classes.representative l.group c).deck
  have hf : Function.Injective f := by
    intro c d he
    have h := (Classes.class_eq_iff l.group (Classes.representative l.group c)
      (Classes.representative l.group d)).mpr ⟨1,Or.inl (by simpa [f] using he.symm)⟩
    simpa only [Classes.class_representative] using h
  let := hf.countable
  let V (c : Classes.Primitive l.group) : Set (OrbitSurface H) :=
    {x | infDist x (nativeLiftIsometry H l '' Classes.trace l.group c) ≤ 0}
  let U := ⋃ c, V c
  have hU : MeasurableSet U := MeasurableSet.iUnion fun c =>
    (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
  have hV (c : Classes.Primitive l.group) : area H (V c) = 0 := by
    apply le_antisymm _ bot_le
    change area H (V c) ≤ (0 : ℝ≥0∞)
    simpa only [Real.sinh_zero,mul_zero,ENNReal.ofReal_zero] using
      original_root_fibre_waist_area_le H l c 0
  have hNull : area H U = 0 := measure_iUnion_null hV
  rw [surfaceFrameLaw_eq_frame_read, Measure.map_apply (measurable_readFrameSurface H)
    (measurableSet_nearby_waist_zero_radius L)]
  apply le_antisymm _ bot_le
  refine (measure_mono (t := frameBase H ⁻¹' U) ?_).trans ?_
  · intro f hf
    have hAtLeast := (le_nearbySimpleWaistCount_iff 0 0 L (readFrameSurface H f) 1).mp hf
    obtain ⟨a,hNear,_⟩ := hAtLeast
    obtain ⟨g,b,c,_,_,_,_,_,_,_,_,hClose⟩ :=
      read_frame_nearby_waist_original H l f 0 0 L (a 0) (hNear 0)
    exact mem_iUnion.mpr ⟨c,hClose⟩
  · rw [← Measure.map_apply (measurable_frameBase H) hU,frameBase_map_normalized]
    change ((area H univ)⁻¹ • area H) U ≤ 0
    rw [Measure.smul_apply,smul_eq_mul,hNull,mul_zero]

universe v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {Hgeo : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization Hgeo} {hc : CompleteAmbient A}

private theorem original_wp_zero_radius_waist (B : SourceBundle A hc) (g n : ℕ)
    (hs : WP.Stable g n) (L : ℝ) :
    ∀ᵐ Γ ∂(surfaceRootedWPLaw B g n hs), nearbySimpleWaistCount 0 0 L Γ = 0 := by
  rw [ae_iff]
  have he : {Γ : SurfaceGroup | ¬nearbySimpleWaistCount 0 0 L Γ = 0} =
      {Γ : SurfaceGroup | 0 < nearbySimpleWaistCount 0 0 L Γ} := by
    ext Γ
    exact Nat.pos_iff_ne_zero.symm
  rw [he, surfaceRootedWPLaw, Measure.bind_apply (measurableSet_nearby_waist_zero_radius L)
    (measurable_sourceSurfaceLaw B g n hs).aemeasurable]
  simp only [surfaceFrameLaw_zero_radius_waist,lintegral_zero]

private theorem avoids_simple_waists_of_zero_radius_boxes (Γ : SurfaceGroup)
    (hAll : ∀ N : ℕ, nearbySimpleWaistCount 0 0 (N : ℝ) Γ = 0) :
    ∀ (a : PSL2), IsPrimitiveIn Γ.val.group a → IsAxial a →
      hasSimpleWaistTrace Γ a → UpperHalfPlane.I ∉ translatedAxis Γ a := by
  intro a hp ha hS hHit
  obtain ⟨g,x,hx,hRoot⟩ := mem_iUnion.mp hHit
  let E := pslToIsometryHom (g : PSL2)
  let J := Γ.val.group.map pslToIsometryHom
  have hMem : E ∈ J := Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩
  have hE : IsometricDeckConjugacy Γ Γ E :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (J.le_normalizer hMem)
  let a₀ : Deck Γ := ⟨a,hp.1⟩
  let b := (isometricDeckEquiv Γ Γ E hE a₀ : PSL2)
  have hp' := (primitive_isometricDeckEquiv_iff hE a₀).mpr hp
  have ha' := (axial_isometricDeckEquiv_iff hE a₀).mpr ha
  have hS' := (simple_isometricDeckEquiv_iff hE a₀ ha).mpr hS
  have hAxis : UpperHalfPlane.I ∈ axisSet b := by
    change UpperHalfPlane.I ∈ axisSet (isometricDeckEquiv Γ Γ E hE a₀ : PSL2)
    rw [axisSet_isometricDeckEquiv hE a₀ ha]
    exact ⟨x,hx,hRoot⟩
  obtain ⟨N, hLen⟩ := exists_nat_gt (pslWaistLength b)
  have hNonneg : 0 ≤ pslWaistLength b := by
    obtain ⟨f,hf,P,hP,hF⟩ := ha'
    rw [pslWaistLength_eq_period b f hf P hP hF]
    exact hP.le
  have hNear : nearbySimpleWaist 0 0 (N : ℝ) Γ b :=
    ⟨hp',ha',hS',⟨hNonneg,hLen.le⟩,UpperHalfPlane.I,mem_closedBall_self le_rfl,hAxis⟩
  have hPos := (le_nearbySimpleWaistCount_iff 0 0 (N : ℝ) Γ 1).mpr
    ⟨fun _ => b,fun _ => hNear,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  rw [hAll N] at hPos
  omega

/-- Area-rooted original WP surfaces almost surely have no simple waist
through the actual root. -/
theorem ae_original_wp_avoids_simple_waist_traces (B : SourceBundle A hc)
    (g n : ℕ) (hs : WP.Stable g n) :
    ∀ᵐ Γ ∂(surfaceRootedWPLaw B g n hs), ∀ (a : PSL2), IsPrimitiveIn Γ.val.group a →
      IsAxial a → hasSimpleWaistTrace Γ a → UpperHalfPlane.I ∉ translatedAxis Γ a := by
  have hN (N : ℕ) := original_wp_zero_radius_waist B g n hs (N : ℝ)
  filter_upwards [ae_all_iff.mpr hN] with Γ hAll
  exact avoids_simple_waists_of_zero_radius_boxes Γ hAll

/-- The exact same limiting (20.1) law assigns zero root probability to
every simple-waist trace, by taking the zero-distance boxes. -/
theorem ae_original_wp_limit_avoids_simple_waist_traces
    (B : SourceBundle A hc) (C : QuotientClassicalGeometry)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k))
    (hpos : ∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun k => cuspDensity (gs k) (ns k)) atTop (𝓝 lam)) :
    ∀ᵐ Γ ∂η, ∀ (a : PSL2), IsPrimitiveIn Γ.val.group a → IsAxial a →
      hasSimpleWaistTrace Γ a → UpperHalfPlane.I ∉ translatedAxis Γ a := by
  have hN (N : ℕ) : ∀ᵐ Γ ∂η, nearbySimpleWaistCount 0 0 (N : ℝ) Γ = 0 := by
    let f (Γ : SurfaceGroup) : ℝ≥0∞ := nearbySimpleWaistCount 0 0 (N : ℝ) Γ
    have hf : Measurable f :=
      (measurable_of_countable (fun x : ℕ => (x : ℝ≥0∞))).comp
        (measurable_nearbySimpleWaistCount 0 0 N)
    have hz (k : ℕ) : ∫⁻ Γ, f Γ ∂(surfaceRootedWPLaw B (gs k) (ns k) (hs k)) = 0 := by
      rw [lintegral_eq_zero_iff hf]
      filter_upwards [original_wp_zero_radius_waist B (gs k) (ns k) (hs k) N] with Γ hΓ
      simp [f,hΓ]
    have hLim := actual_wp_nearby_waist_count_mean_tendsto B C lam η hA gs ns hs hpos hg hd
      0 0 N le_rfl (Nat.cast_nonneg N)
    change Tendsto (fun k => ∫⁻ Γ, f Γ ∂(surfaceRootedWPLaw B (gs k) (ns k) (hs k)))
      atTop (𝓝 (∫⁻ Γ, f Γ ∂η)) at hLim
    simp only [hz] at hLim
    have hZero : ∫⁻ Γ, f Γ ∂η = 0 := tendsto_nhds_unique hLim tendsto_const_nhds
    rw [lintegral_eq_zero_iff hf] at hZero
    filter_upwards [hZero] with Γ hΓ
    change ((nearbySimpleWaistCount 0 0 (N : ℝ) Γ : ℕ) : ℝ≥0∞) = 0 at hΓ
    exact_mod_cast hΓ
  filter_upwards [ae_all_iff.mpr hN] with Γ hAll
  exact avoids_simple_waists_of_zero_radius_boxes Γ hAll

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
