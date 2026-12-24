import Papers.WP.Proof.Local.BorderedSource.FrickeExhaustion
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.NativeMixedCap
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.BadCapScreenExhaustion
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.BadCapScreenExact
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeBadCapInteriorAnchor
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PhysicalCapCutoffExhaustion
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootWaistTraceNull
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCapWaistLebesgue

/-! The original positive-density WP cap multiplicity and anchor from the
finite-type mixed Fricke exhaustion on the very same actual groups. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry
open WP.V5.Local.ParabolicMean WP.RandomGeometry WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.InvariantLaw WP.V5.Local.TupleIntegral WP.V5.Local.FrameRight
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapAnchor WP.V5.Local.WordGraphBorel
open WP.V5.Stage1 WP.V5.ActualCutFibres WP.Topology.StandardOrientable
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Local.AreaRootedClasses WP.V5.Local.QuotientMassTransport

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

private theorem capTypeStable (j : ℕ) : WP.Stable 0 (j+3) := by
  unfold WP.Stable
  omega


private abbrev CapFricke (W0 : ClassicalWPSource SB) (j : ℕ) :=
  TotalModuli (W0.typeData 0 (j+3) (capTypeStable j)).referencePeripheral (oneWaistFace (j+2))

private theorem exact_cap_hits_nested_fricke (W0 : ClassicalWPSource SB)
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (j : ℕ)
    (hInfinite : area Γ univ = ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z → ∀ (B : Set Z) (g m : ℕ),
      Nonempty (PairModel Z B g m) → g = 0)
    (σ : ℕ → Set (CapFricke W0 j)) (hMono : Monotone σ) (hExhaust : (⋃ i, σ i) = univ)
    (L : ℝ) (D : ℕ → ℝ) (hD : ∀ i : ℕ, (i : ℝ) ≤ D i)
    (b : NativeAxialPrimitive Γ) (hSimple : hasSimpleWaistTrace Γ b.val)
    (hOff : UpperHalfPlane.I ∉ translatedAxis Γ b.val)
    (hArea : waistOpenSideArea Γ b.val UpperHalfPlane.I = ENNReal.ofReal (localFiniteCapArea j))
    (hWidth : pslWaistLength b.val ≤ L) :
    ∀ᶠ i : ℕ in atTop, intrinsicRootFrickeWaist
      (W0.typeData 0 (j+3) (capTypeStable j)).referencePeripheral (oneWaistFace (j+2)) (σ i) (j+2)
      (1 / ((i : ℝ)+1)) L (i : ℝ) (2*D i+L) Γ b.val := by
  let p : WaistSideRoot := ⟨((Γ,b.val),UpperHalfPlane.I),b.property.1.1,b.property.2,hOff⟩
  have hFinite : waistOpenSideArea Γ b.val UpperHalfPlane.I ≠ ⊤ :=
    hArea.trans_ne ENNReal.ofReal_ne_top
  obtain ⟨k,hStable,hK,hAreaK,hCusps,hMore,_,ρ,hρ,_⟩ :=
    native_finite_planar_cap_wp_fricke_point W0 p l b.property.1 hSimple hInfinite hFinite hPlan
  have hAs : ENNReal.ofReal (2 * Real.pi * ((k : ℝ)-1)) =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ)+1)) := hAreaK.symm.trans hArea
  have hReal := (ENNReal.ofReal_eq_ofReal_iff (by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK
    exact mul_nonneg (by positivity) (by linarith)) (by positivity)).mp hAs
  have hK' : k = j+2 := by
    have h := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hReal
    have he : (k : ℝ) = (j : ℝ)+2 := by linarith
    exact_mod_cast he
  subst k
  have hPoint : ∃ i, groupInFrickeScreen
      (W0.typeData 0 (j+3) (capTypeStable j)).referencePeripheral (oneWaistFace (j+2))
      (σ i) (waistSideGroup p) := by
    have hMem : (Quot.mk _ ρ : CapFricke W0 j) ∈ ⋃ i, σ i := by rw [hExhaust]; exact mem_univ _
    obtain ⟨i,hi⟩ := mem_iUnion.mp hMem
    exact ⟨i,ρ,hi,hρ⟩
  exact eventually_intrinsicRootFrickeWaist_of_exhausted_class _ _ σ hMono Γ l b.val p rfl
    (j+2) L D hD b.property.1 hSimple (actual_finite_waist_side_separates p l b.property.1 hSimple hInfinite hFinite)
    ⟨actual_psl_waist_length_pos b.val b.property.2,hWidth⟩ ⟨hCusps,hMore⟩ hFinite hPoint

private theorem capInterior_count_le_nested_fricke (W0 : ClassicalWPSource SB)
    (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (hInfinite : area Γ univ = ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z → ∀ (B : Set Z) (g m : ℕ),
      Nonempty (PairModel Z B g m) → g = 0)
    (σ : ∀ j, ℕ → Set (CapFricke W0 j))
    (hMono : ∀ j, Monotone (σ j)) (hExhaust : ∀ j, (⋃ i, σ j i) = univ)
    (h : ℝ) (D : ℕ → ℕ → ℝ) (hD : ∀ j (i : ℕ), (i : ℝ) ≤ D j i)
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hRead : ∀ j i Δ, N j i (quotientBall C Δ (r j i)) =
      intrinsicRootFrickeWaistCount (W0.typeData 0 (j+3) (capTypeStable j)).referencePeripheral
        (oneWaistFace (j+2)) (σ j i) (j+2) (1 / ((i : ℝ)+1)) (h * localFiniteCapArea j)
        (i : ℝ) (2*D j i+h * localFiniteCapArea j) Δ) (q : OrbitSurface Γ) :
    (({K ∈ nativePSLBadGeodesicCaps Γ l h | q ∈ interior K}.encard : ℕ∞) : ℝ≥0∞) ≤
      ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞) := by
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨x,hx⟩ := projection_surjective Γ q
  let g := FrameArea.uprightFrame x
  let f := frameProjection Γ g
  let Δ := reframedSurface Γ g
  let E : DeckIsometry := (pslToIsometryHom g).symm
  let hE := isometricDeckConjugacy_symm (reframe_back_deck_conjugacy Γ g)
  have hRoot : E x = UpperHalfPlane.I := by
    change g⁻¹ • x = UpperHalfPlane.I
    calc
      _ = g⁻¹ • (g • UpperHalfPlane.I) := congrArg (g⁻¹ • ·) (FrameArea.uprightFrame_smul_I x).symm
      _ = _ := inv_smul_smul _ _
  obtain ⟨lΔ⟩ := CoherentLift.nonempty_conjugate_lift Γ.val.group Δ.val.group g⁻¹
    (reframed_group_map Γ g) l
  have hInfiniteΔ : area Δ univ = ⊤ := by
    rw [← (reframePointEquiv_measurePreserving C Γ g).map_eq,
      Measure.map_apply (reframePointEquiv_measurePreserving C Γ g).measurable MeasurableSet.univ,
      preimage_univ]
    exact hInfinite
  have hPlanΔ (Z : Set (OrbitSurface Δ)) (hZ : IsCompact Z) (B : Set Z) (g m : ℕ)
      (hM : Nonempty (PairModel Z B g m)) : g = 0 := by
    let J := isometricQuotientHomeomorph hE
    let F := J.symm.isEmbedding.homeomorphImage Z
    obtain ⟨M⟩ := hM
    exact hPlan (J.symm '' Z) (hZ.image J.symm.continuous) (F.symm ⁻¹' B) g m
      ⟨⟨F.symm.trans M.homeomorph,fun z => M.mem_boundary_iff (F.symm z)⟩⟩
  have hFrame : frameBase Γ f = projection Γ x := by
    rw [frameBase_projection,FrameArea.uprightFrame_smul_I]
  have hFrameQ : frameBase Γ f = q := hFrame.trans hx
  apply actual_native_bad_cap_interior_count_le_sum_of_area_counts Γ l h q
    (fun K hK _ => actual_native_bad_cap_has_fixed_physical_area Γ l h hInfinite hPlan K hK)
  intro j
  simp_rw [← hFrameQ,quotientBallAt_frameBase_eq C Γ f,hRead,hFrame]
  exact actual_fixed_area_bad_caps_le_intrinsic_screen_sup_of_eventually Γ Δ l lΔ E hE x hRoot
    h j _ _ (σ j) (fun i => 1 / ((i : ℝ)+1)) (fun i => i) (fun i => 2*D j i+h * localFiniteCapArea j)
    (exact_cap_hits_nested_fricke W0 Δ lΔ j hInfiniteΔ hPlanΔ (σ j) (hMono j) (hExhaust j)
      (h * localFiniteCapArea j) (D j) (hD j))

/-- Summing the fixed physical areas never counts one actual bad cap
twice. The weights are solely its exact original area equalities. -/
theorem sum_of_fixed_area_bad_caps_le_actual_interior_count
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (h : ℝ) (q : OrbitSurface Γ) :
    (∑' j, (({K ∈ nativePSLBadGeodesicCaps Γ l h | q ∈ interior K ∧
      area Γ K = ENNReal.ofReal (localFiniteCapArea j)}.encard : ℕ∞) : ℝ≥0∞)) ≤
      (({K ∈ nativePSLBadGeodesicCaps Γ l h | q ∈ interior K}.encard : ℕ∞) : ℝ≥0∞) := by
  classical
  let Q : Set (Set (OrbitSurface Γ)) :=
    {K ∈ nativePSLBadGeodesicCaps Γ l h | q ∈ interior K}
  let S (j : ℕ) : Set Q := {K | area Γ K.val = ENNReal.ofReal (localFiniteCapArea j)}
  let T (j : ℕ) : Set (Set (OrbitSurface Γ)) := {K ∈ nativePSLBadGeodesicCaps Γ l h |
    q ∈ interior K ∧ area Γ K = ENNReal.ofReal (localFiniteCapArea j)}
  have hInj : Function.Injective (fun j : ℕ => ENNReal.ofReal (localFiniteCapArea j)) := by
    intro i j hij
    have hAreaNonneg (k : ℕ) : 0 ≤ localFiniteCapArea k := by
      unfold localFiniteCapArea
      positivity
    have hArea := (ENNReal.ofReal_eq_ofReal_iff (hAreaNonneg i) (hAreaNonneg j)).mp hij
    have hReal := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hArea
    exact_mod_cast add_right_cancel hReal
  have hTerm (j : ℕ) :
      (∑' K : Q, (S j).indicator (fun _ => (1 : ℝ≥0∞)) K) = ((T j).encard : ℝ≥0∞) := by
    let e : S j ≃ T j :=
      ⟨fun K => ⟨K.val.val,K.val.property.1,K.val.property.2,K.property⟩,
        fun K => ⟨⟨K.val,K.property.1,K.property.2.1⟩,K.property.2.2⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [← tsum_subtype (S j) (fun _ => (1 : ℝ≥0∞)),← ENNReal.tsum_set_one (T j)]
    exact e.tsum_eq (fun _ => 1)
  have hPoint (K : Q) : (∑' j, (S j).indicator (fun _ => (1 : ℝ≥0∞)) K) ≤ 1 := by
    by_cases hType : ∃ j, K ∈ S j
    · obtain ⟨j,hj⟩ := hType
      rw [tsum_eq_single j]
      · rw [indicator_of_mem hj]
      · intro i hi
        apply indicator_of_notMem
        intro hmem
        exact hi (hInj (hmem.symm.trans hj))
    · have hZero (j : ℕ) : (S j).indicator (fun _ => (1 : ℝ≥0∞)) K = 0 :=
        indicator_of_notMem (fun hmem => hType ⟨j,hmem⟩) _
      simp only [hZero,tsum_zero,zero_le]
  change (∑' j, ((T j).encard : ℝ≥0∞)) ≤ (Q.encard : ℝ≥0∞)
  simp_rw [← hTerm, ← ENNReal.tsum_set_one Q]
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum hPoint

/-- The ordinary topology of the finite-type one-waist Fricke faces.
The topology here is the original total unmarked quotient topology. -/
def OneWaistFrickeTopology (W0 : ClassicalWPSource SB) : Prop :=
  ∀ j, T2Space (CapFricke W0 j) ∧ LocallyCompactSpace (CapFricke W0 j)

/-- The original positive-density WP law satisfies (X.3) and (X.4)
with the same physical cap family and the original area normalization.
The only additional screen input is the ordinary finite-type topology. -/
theorem actual_original_bad_cap_moment_and_anchor
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (hTopology : OneWaistFrickeTopology W0)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hIRS : IsSurfaceIRS η) (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hpos : ∀ m, G.wpMeasure (gs m) (ns m) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hdens : Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 lam))
    (hAnnealed : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z →
      ∀ (B : Set Z) (g m : ℕ), Nonempty (PairModel Z B g m) → g = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ capSubcriticalExponent lam / (4 * Real.pi) →
      let f (j : ℕ) := localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L
      let w (j : ℕ) := ((j : ℝ)+2) ^ (1/2 : ℝ) *
        Real.exp (-(capSubcriticalExponent lam - 2*Real.pi*h)*((j : ℝ)+2))
      let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h) (root Γ)
      let M := ∫⁻ Γ, count Γ ∂η
      AEMeasurable count η ∧ M ≤ ENNReal.ofReal (∑' j, f j) ∧
        M ≤ ENNReal.ofReal (K*h^2*(∑' j, w j)) ∧ M < ⊤ ∧
        ∀ᵐ Γ ∂η, ∀ Y : Set (OrbitSurface Γ), area Γ Y ≠ 0 →
          let F := {E ∈ nativePSLBadGeodesicCaps Γ (lifts Γ) h | Y ⊆ E}
          F.Finite ∧ sSup (area Γ '' F) < ⊤ := by
  classical
  obtain ⟨K,hK,hTail⟩ := actual_bad_cap_integrated_density_tail P G lam hlam
  refine ⟨K,hK,?_⟩
  intro h hh hH
  have hScreen (j : ℕ) : ∃ σ : ℕ → Set (CapFricke W0 j), Monotone σ ∧
      (∀ i, IsCompact (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ := by
    let : T2Space (CapFricke W0 j) := (hTopology j).1
    let : LocallyCompactSpace (CapFricke W0 j) := (hTopology j).2
    exact total_fricke_exhaustion_of_locallyCompact_topology
      (W0.typeData 0 (j+3) (capTypeStable j)).referencePeripheral (oneWaistFace (j+2))
  choose σ hσMono hσReg hσUnion using hScreen
  let d (i : ℕ) : ℝ := 1 / ((i : ℝ)+1)
  let t (i : ℕ) : ℝ := i
  let L (j : ℕ) := h * localFiniteCapArea j
  have hdAnti : Antitone d := by
    intro i j hij
    dsimp [d]
    gcongr
  have hEach (j : ℕ) := actual_nested_fricke_screen_ball_mean T MI W0 S C η gs ns hs hpos hg lam hlam
    hdens hAnnealed j (W0.typeData 0 (j+3) (capTypeStable j)) (oneWaistFace (j+2)) (σ j)
    (fun i => (hσReg j i).1) (fun i => (hσReg j i).2) (hσMono j)
    d t (L j) (by intro i; dsimp [d]; positivity)
    (by dsimp [L,localFiniteCapArea]; positivity) (fun i => Nat.cast_nonneg i)
    hdAnti (fun _ _ hij => Nat.cast_le.mpr hij)
  choose D r N hD hr hN hRead hMono hMean using hEach
  have hNMono : ∀ᵐ Γ ∂η, ∀ j, Monotone (fun i =>
      (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)) := by
    apply Filter.Eventually.of_forall
    intro Γ j i i' hi
    change (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ≤
      (N j i' (quotientBall C Γ (r j i')) : ℝ≥0∞)
    have hj := hMono j Γ hi
    exact_mod_cast hj
  have hPhysical := hGeo.mono (fun Γ hΓ q => capInterior_count_le_nested_fricke W0 C Γ
    (lifts Γ) hΓ.1 hΓ.2 σ hσMono hσUnion h D hD r N hRead q)
  have hDom : ∀ᵐ Γ ∂η, ∀ᵐ q ∂area Γ,
      capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h) q ≤
        ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞) := by
    filter_upwards [hPhysical] with Γ hΓ
    filter_upwards [actual_native_bad_cap_multiplicity_eq_interior_ae Γ (lifts Γ) h] with q hEq
    exact hEq ▸ hΓ q
  let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h) (root Γ)
  let screened (Γ : SurfaceGroup) := ∑' j, ⨆ i, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)
  have hNull := ae_original_wp_limit_avoids_simple_waist_traces SB C lam η hAnnealed
    gs ns hs hpos hg hdens
  have hEq : count =ᵐ[η] screened := by
    filter_upwards [hPhysical,hNull] with Γ hΓ hAvoid
    let l := lifts Γ
    let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
    let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
    have hInterior := actual_native_bad_cap_multiplicity_eq_interior_at_root Γ l h hAvoid
    change capMultiplicity Γ (nativePSLBadGeodesicCaps Γ l h) (root Γ) = _
    rw [hInterior]
    refine le_antisymm (hΓ (root Γ)) ?_
    refine le_trans ?_ (sum_of_fixed_area_bad_caps_le_actual_interior_count Γ l h (root Γ))
    change (∑' j, ⨆ i, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)) ≤ _
    apply ENNReal.tsum_le_tsum
    intro j
    apply iSup_le
    intro i
    rw [hRead]
    exact actual_intrinsic_fixed_screen_count_le_bad_caps Γ l h j
      (W0.typeData 0 (j+3) (capTypeStable j)) (oneWaistFace (j+2)) (σ j i)
      (d i) (t i) (2*D j i+L j)
  have hScreenMeas : Measurable screened := by
    apply Measurable.tsum
    intro j
    apply Measurable.iSup
    intro i
    exact ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hN j i)).comp
      (measurable_quotientBall C (r j i))
  have hMoment := actual_bad_cap_screen_root_mean_le P G C η lam hlam h hh hH r N hN hNMono hMean
  have hInt := lintegral_congr_ae hEq
  have hSharp := hInt.trans_le hMoment.1
  exact ⟨hScreenMeas.aemeasurable.congr hEq.symm,hSharp,
    hSharp.trans (ENNReal.ofReal_le_ofReal (hTail h hh hH).2.2),hInt.trans_lt hMoment.2,
    actual_bad_cap_anchor_of_ae_physical_point_screen_bound P G C η hIRS lam hlam h hh hH
      (fun Γ => nativePSLBadGeodesicCaps Γ (lifts Γ) h)
      (fun Γ => nativePSLBadGeodesicCaps_finite_area Γ (lifts Γ) (C.geometry Γ) h)
      r N hN hNMono hDom hMean⟩

/-- The first line of (X.3) is an equality for the paper's complete
actual bad cap family on its original rooted law. -/
theorem actual_original_bad_cap_moment_eq_intensity_sum
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (hTopology : OneWaistFrickeTopology W0)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hpos : ∀ m, G.wpMeasure (gs m) (ns m) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hdens : Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 lam))
    (hAnnealed : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z →
      ∀ (B : Set Z) (g m : ℕ), Nonempty (PairModel Z B g m) → g = 0)
    (h : ℝ) (hh : 0 ≤ h) :
    let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h) (root Γ)
    AEMeasurable count η ∧
    (∫⁻ Γ, count Γ ∂η) =
      ∑' j : ℕ, ENNReal.ofReal (localFiniteCapArea j) *
        ∫⁻ L in Ioc 0 (h * localFiniteCapArea j),
          ENNReal.ofReal (localCapWaistDensity P G lam j L) := by
  let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h) (root Γ)
  let d (i : ℕ) : ℝ := 1 / ((i : ℝ)+1)
  let L (j : ℕ) := h * localFiniteCapArea j
  let N (j : ℕ) := nativeOpenCapRootCount (fun _ => True) j 0 (L j)
  let ref (j : ℕ) := (W0.typeData 0 (j+3) (capTypeStable j)).referencePeripheral
  have hd (i : ℕ) : 0 < d i := by dsimp [d]; positivity
  have hL (j : ℕ) : 0 ≤ L j := by dsimp [L,localFiniteCapArea]; positivity
  have hScreen (j : ℕ) : ∃ σ : ℕ → Set (CapFricke W0 j), Monotone σ ∧
      (∀ i, IsCompact (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ := by
    let : T2Space (CapFricke W0 j) := (hTopology j).1
    let : LocallyCompactSpace (CapFricke W0 j) := (hTopology j).2
    exact total_fricke_exhaustion_of_locallyCompact_topology (ref j) (oneWaistFace (j+2))
  choose σ hσMono hσReg hσUnion using hScreen
  let accepts (j i : ℕ) (p : WaistSideRoot) :=
    groupInIntrinsicFrickeScreen (ref j) (oneWaistFace (j+2)) (σ j i) (waistSideGroup p) ∧
      ¬waistSideDeepCusp p (i : ℝ)
  have hEach (j i : ℕ) : ∃ (D : ℝ) (r : ℝ≥0) (F : CompactGHP → ℕ),
      (i : ℝ) ≤ D ∧
      (∀ Γ, F (quotientBall C Γ r) =
        intrinsicRootFrickeWaistCount (ref j) (oneWaistFace (j+2)) (σ j i)
          (j+2) (d i) (L j) i (2*D+L j) Γ) ∧
      ∀ Γ, nativeOpenCapRootCount (accepts j i) j (d i) (L j) Γ =
        (F (quotientBall C Γ r) : ℝ≥0∞) := by
    let R := W0.typeData 0 (j+3) (capTypeStable j)
    obtain ⟨D₀,_,hBound₀⟩ := compact_actual_fricke_screen_retained_bound R (oneWaistFace (j+2)) (σ j i)
      (hσReg j i).1 (j+2) (d i) (L j) (i : ℝ) (hd i) (Nat.cast_nonneg i)
    let D := max (i : ℝ) D₀
    have hDi : (i : ℝ) ≤ D := le_max_left _ _
    have hD : 0 ≤ D := (Nat.cast_nonneg i).trans hDi
    have hBound : FrickeScreenRetainedBound (ref j) (oneWaistFace (j+2)) (σ j i)
        (j+2) (d i) (L j) (i : ℝ) D :=
      fun p hp x hx => (hBound₀ p hp x hx).trans (le_max_right _ _)
    let r : ℝ≥0 := ⟨D+L j+2,by linarith [hL j]⟩
    obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators R
    obtain ⟨M,F,_,_,hBall⟩ := intrinsic_rooted_fricke_count_has_Borel_ball_observable
      (ref j) (oneWaistFace (j+2)) (σ j i) C b hb (hσReg j i).2
      (j+2) (d i) (L j) i D (Nat.cast_nonneg _) hD (hL j) hBound r rfl
    refine ⟨D,r,F,hDi,hBall,?_⟩
    intro Γ
    rw [hBall Γ]
    exact native_accepted_cap_root_count_eq_intrinsic_screen R (oneWaistFace (j+2)) (σ j i) Γ
      (lifts Γ) (d i) (L j) i D (Nat.cast_nonneg _) hBound
  choose D r F hD hRead hReadNative using hEach
  have hNull := ae_original_wp_limit_avoids_simple_waist_traces SB C lam η hAnnealed
    gs ns hs hpos hg hdens
  have hEq : count =ᵐ[η] fun Γ => ∑' j, N j Γ := by
    filter_upwards [hGeo,hNull] with Γ hΓ hAvoid
    let l := lifts Γ
    let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
    let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
    have hSup (j : ℕ) : N j Γ = ⨆ i : ℕ, (F j i (quotientBall C Γ (r j i)) : ℝ≥0∞) := by
      rw [show N j Γ = ⨆ i : ℕ, nativeOpenCapRootCount (accepts j i) j (d i) (L j) Γ from
        native_open_cap_root_count_eq_sup_compact_positive_depth A hc W0 j (capTypeStable j) Γ l
          hΓ.1 hΓ.2 (σ j) (hσMono j) (hσUnion j) (L j)]
      exact iSup_congr fun i => hReadNative j i Γ
    have hPhys := capInterior_count_le_nested_fricke W0 C Γ l hΓ.1 hΓ.2 σ hσMono hσUnion
      h D hD r F hRead (root Γ)
    change (({K ∈ nativePSLBadGeodesicCaps Γ l h | root Γ ∈ interior K}.encard : ℕ∞) : ℝ≥0∞) ≤
      ∑' j, ⨆ i, (F j i (quotientBall C Γ (r j i)) : ℝ≥0∞) at hPhys
    change capMultiplicity Γ (nativePSLBadGeodesicCaps Γ l h) (root Γ) = ∑' j, N j Γ
    rw [actual_native_bad_cap_multiplicity_eq_interior_at_root Γ l h hAvoid]
    simp_rw [hSup]
    refine le_antisymm hPhys (le_trans ?_ (sum_of_fixed_area_bad_caps_le_actual_interior_count Γ l h (root Γ)))
    exact ENNReal.tsum_le_tsum fun j => iSup_le fun i => by
      rw [hRead j i Γ]
      exact actual_intrinsic_fixed_screen_count_le_bad_caps Γ l h j (W0.typeData 0 (j+3) (capTypeStable j))
        (oneWaistFace (j+2)) (σ j i) (d i) i (2*D j i+L j)
  have hN (j : ℕ) : Measurable (N j) :=
    measurable_nativeOpenCapRootCount _ (by simp only [Set.ofPred_true]; exact MeasurableSet.univ) j 0 (L j)
  refine ⟨(Measurable.tsum hN).aemeasurable.congr hEq.symm,?_⟩
  rw [lintegral_congr_ae hEq,lintegral_tsum (fun j => (hN j).aemeasurable)]
  congr 1
  funext j
  let : T2Space (CapFricke W0 j) := (hTopology j).1
  let : LocallyCompactSpace (CapFricke W0 j) := (hTopology j).2
  refine (actual_limit_native_cap_root_expectation_eq_area_times_intensity A hc W0 S j (capTypeStable j)
    C η lam hlam hAnnealed hGeo gs ns hs hpos hg hdens (L j) (hL j)).trans ?_
  exact congrArg (fun m : ℝ≥0∞ => ENNReal.ofReal (localFiniteCapArea j) * m)
    (original_one_waist_lintegral_eq_scalar (L j) (fun L => ENNReal.ofReal (localCapWaistDensity P G lam j L)))

end WP.V5.Local.ConformalWitness.AnchoredHull
