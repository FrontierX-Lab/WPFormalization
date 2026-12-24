import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeGeneratingWindow
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeBallObservable
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ReframedRetainedGap
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicCoreArea
import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RetainedMetricPacking
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CapNeighborhoodArea

noncomputable section
set_option autoImplicit false
open scoped ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External.HyperbolicPacking

private theorem exists_fricke_uniform_disk_constants
    (N : ℕ) (d L t A : ℝ) (hd : 0 < d) :
    ∃ (r : ℝ) (M : ℕ), 0 < r ∧ 2*r ≤ 1/2 ∧ 2*r ≤ d ∧
      2*r ≤ 2*Real.arsinh (Real.exp (-t)/2) ∧
      Real.exp (2*(N : ℝ))*Real.sinh r ≤ Real.sinh (1/4) ∧
      ENNReal.ofReal A + ENNReal.ofReal (2*L*Real.sinh r) <
        ((M+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (diskArea r) := by
  let a := Real.arsinh (Real.exp (-t)/2)
  let b := Real.arsinh (Real.sinh (1/4)/Real.exp (2*(N : ℝ)))
  let r := min (1/4) (min (d/2) (min a b))
  have ha : 0 < a := Real.arsinh_pos_iff.mpr (by positivity)
  have hb : 0 < b := Real.arsinh_pos_iff.mpr
    (div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.exp_pos _))
  have hr₀ : 0 < r := lt_min (by norm_num) (lt_min (half_pos hd) (lt_min ha hb))
  have hr₁ : r ≤ 1/4 := min_le_left _ _
  have hr₂ : r ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃ : r ≤ a := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hr₄ : r ≤ b := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hE : Real.exp (2*(N : ℝ))*Real.sinh r ≤ Real.sinh (1/4) := by
    have h := mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hr₄) (Real.exp_nonneg (2*(N : ℝ)))
    dsimp only [b] at h
    rwa [Real.sinh_arsinh, mul_div_cancel₀ _ (Real.exp_ne_zero _)] at h
  have hV : 0 < diskArea r := by
    unfold diskArea
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sub_pos.mpr (Real.one_lt_cosh.mpr hr₀.ne'))
  let V := ENNReal.ofReal A + ENNReal.ofReal (2*L*Real.sinh r)
  have hVtop : V ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (V.toReal / diskArea r)
  have hM' : V.toReal < (M : ℝ) * diskArea r := (div_lt_iff₀ hV).mp hM
  have hM'' : V.toReal < ((M+1 : ℕ) : ℝ) * diskArea r := by
    exact hM'.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ M) hV.le)
  refine ⟨r,M,hr₀,by linarith only [hr₁],by linarith only [hr₂],by linarith only [hr₃],hE,?_⟩
  change V < _
  rw [← ENNReal.ofReal_toReal hVtop, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hM''


open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.WindowGroup WP.V5.Local.BallBorel
open WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Stage1

/-- Combine the common numerical radius from a compact Fricke screen
with a physically normalized core for every screened side. -/
private theorem retained_radius_of_screen_core_data
    {R : CofiniteSurfaceGroup} {n m : ℕ} (S : PeripheralSystem R.val n)
    (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))
    (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hCompact : IsCompact σ)
    (k : ℕ) (d L t A : ℝ) (hd : 0 < d) (ht : 0 ≤ t)
    (hCore : ∀ p : WaistSideRoot, frickeScreenedSide S Z σ k d L t p →
      let H := waistSideGroup p
      ¬IsCyclic (Deck H) ∧
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≤ ENNReal.ofReal A ∧
      ∃ a : PSL2, IsPrimitiveIn H.val.group a ∧ IsAxial a ∧ hasSimpleWaistTrace H a ∧
        pslWaistLength a = pslWaistLength p.val.1.2 ∧
        frontier (coreDomain H.val.group) ⊆ translatedAxis H a) :
    ∃ D : ℝ, 0 ≤ D ∧ FrickeScreenRetainedBound S Z σ k d L t D := by
  obtain ⟨N,hN⟩ := compact_fricke_screen_generated_fullWindow S Z b hb σ hCompact
  obtain ⟨r,M,hr,hShort,hBoundary,hCusp,hI,hMass⟩ :=
    exists_fricke_uniform_disk_constants N d L t A hd
  refine ⟨2*r*(M : ℝ),by positivity,?_⟩
  intro p hp
  let Γ := p.val.1.1
  let H := waistSideGroup p
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lH := waistSideInheritedLift p l
  obtain ⟨hNC,hArea,a,ha,hAx,hS,hLen,hFront⟩ := hCore p hp
  obtain ⟨hP,hSimple,hSep,hLength,_,_,hFricke,hDepth⟩ := hp
  obtain ⟨g,hGen⟩ := hN H hFricke
  have hGap (z : ℍ) (hz : z ∈ waistRetainedLift p t) :
      ∀ g ∈ H.val.group, g ≠ 1 → 2*r ≤ dist z (g • z) := by
    have hB : 2*r ≤ pslWaistLength a := hBoundary.trans (hLen ▸ hLength.1)
    exact retained_displacement_gap_of_reframed_generating_window H g N hGen hNC a ha
      hAx hS hFront t r hShort hB hCusp hI z hz.2
  apply waist_retained_diameter_of_displacement_gap p l lH hSimple t r ht hr M hDepth hGap
  have hSnh : 0 ≤ Real.sinh r := (Real.sinh_pos_iff.mpr hr).le
  have hTube : 2 * pslWaistLength p.val.1.2 * Real.sinh r ≤ 2 * L * Real.sinh r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLength.2 (by norm_num)) hSnh
  have hBudget := add_le_add hArea (ENNReal.ofReal_le_ofReal hTube)
  exact ((waist_side_retained_ball_neighborhood_area_le p l lH hP hSimple hSep t r).trans
    hBudget).trans_lt hMass


open MeasureTheory Filter
open scoped NNReal _root_.Topology
open WP.V5.Local.WPSource WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting
open WP.External WP.External.HyperbolicPacking

universe u v w

theorem exists_actual_fricke_reference_generators
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
    (S : ClassicalWPTypeSource B g n hs) :
    ∃ (m : ℕ) (b : Fin m → Deck S.reference.val), Subgroup.closure (range b) = ⊤ := by
  let R := S.reference.val
  have hF := (WP.V5.Local.WeilPetersson.Classical.reference_pants_finite_type S).1
  obtain ⟨s,hs,hS⟩ := (Subgroup.fg_iff (Deck R)).mp hF
  let := hS.fintype
  let v := (Fintype.equivFin ↥s).symm
  let b (i : Fin (Fintype.card ↥s)) : Deck R :=
    ⟨(v i).val, hs ▸ Subgroup.subset_closure (v i).property⟩
  refine ⟨_,b,top_unique ?_⟩
  intro a _
  have hRange : (Deck R).subtype '' range b = s := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact (v i).property
    · intro hx
      obtain ⟨i,hi⟩ := v.surjective (⟨x,hx⟩ : ↥s)
      exact ⟨b i,mem_range_self i,congrArg Subtype.val hi⟩
  have hClosure : (Subgroup.closure (range b)).map (Deck R).subtype = (Deck R) := by
    rw [MonoidHom.map_closure,hRange,hs]
  have ha : (a : PSL2) ∈ (Subgroup.closure (range b)).map (Deck R).subtype := hClosure.symm ▸ a.property
  obtain ⟨c,hc,he⟩ := Subgroup.mem_map.mp ha
  exact (Subtype.ext he : c = a) ▸ hc


section ActualFricke

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {Hgeo : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization Hgeo}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  (S : ClassicalWPTypeSource B g n hs) (Z : Set (Fin n))
  (σ : Set (TotalModuli S.referencePeripheral Z))

/-- Compactness in the actual Fricke source bounds the intrinsic radius
of every actual retained cap. This is the physical diameter input to (X.1). -/
theorem compact_actual_fricke_screen_retained_bound
    (hCompact : IsCompact σ) (k : ℕ) (d L t : ℝ) (hd : 0 < d) (ht : 0 ≤ t) :
    ∃ D : ℝ, 0 ≤ D ∧ FrickeScreenRetainedBound S.referencePeripheral Z σ k d L t D := by
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators S
  apply retained_radius_of_screen_core_data S.referencePeripheral Z σ b hb hCompact
    k d L t (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) hd ht
  intro p hp
  let Γ := p.val.1.1
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lH := waistSideInheritedLift p l
  obtain ⟨hNC,hArea,hBorder⟩ :=
    actual_fricke_screened_cap_area_and_boundary S σ p l lH k d L t hp
  exact ⟨hNC,hArea.le,hBorder⟩

/-- The count of retained caps containing the root off their waist is a
uniformly bounded measurable function of the actual pointed measured ball
at radius D+L+2 for an intrinsic compact screen. -/
theorem compact_actual_fricke_screen_has_Borel_ball_observable
    (C : QuotientClassicalGeometry) (hCompact : IsCompact σ) (hσ : MeasurableSet σ)
    (hIntrinsic : FrickeScreenIntrinsic S.referencePeripheral Z σ)
    (k : ℕ) (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    ∃ (D : ℝ) (r : ℝ≥0) (M : ℕ) (N : CompactGHP → ℕ),
      0 ≤ D ∧ (r : ℝ) = D+L+2 ∧ Measurable N ∧ (∀ x, N x ≤ M) ∧
      ∀ Γ, N (quotientBall C Γ r) =
        rootFrickeScreenedWaistCount S.referencePeripheral Z σ k d L t (2*D+L) Γ := by
  obtain ⟨D,hD,hBound⟩ := compact_actual_fricke_screen_retained_bound S Z σ hCompact
    k d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators S
  let r : ℝ≥0 := ⟨D+L+2,by positivity⟩
  obtain ⟨M,N,hN,hUpper,hBall⟩ := rooted_fricke_count_has_Borel_ball_observable
    S.referencePeripheral Z σ C b hb hσ hIntrinsic k d L t D ht hD hL hBound r rfl
  exact ⟨D,r,M,N,hD,rfl,hN,hUpper,hBall⟩

end ActualFricke

/-- The rooted WP expectations of the retained cap count off the waist
converge to the expectation on the same law in (20.1). -/
theorem actual_wp_fricke_screen_count_mean_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {Hgeo : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization Hgeo} {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {g n : ℕ} {hs₀ : WP.Stable g n}
    (S : ClassicalWPTypeSource B g n hs₀) (Z : Set (Fin n))
    (σ : Set (TotalModuli S.referencePeripheral Z))
    (C : QuotientClassicalGeometry) (hCompact : IsCompact σ) (hσ : MeasurableSet σ)
    (hIntrinsic : FrickeScreenIntrinsic S.referencePeripheral Z σ)
    (k : ℕ) (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto
      (fun j => ∫⁻ Γ, (rootFrickeScreenedWaistCount S.referencePeripheral Z σ k d L t (2*D+L) Γ
        : ℝ≥0∞) ∂(surfaceRootedWPLaw B (gs j) (ns j) (hs j)))
      atTop (𝓝 (∫⁻ Γ,
        (rootFrickeScreenedWaistCount S.referencePeripheral Z σ k d L t (2*D+L) Γ : ℝ≥0∞) ∂η)) := by
  obtain ⟨D,hD,hBound⟩ := compact_actual_fricke_screen_retained_bound S Z σ hCompact
    k d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators S
  let r : ℝ≥0 := ⟨D+L+2,by positivity⟩
  let ν (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
  let (j : ℕ) : IsProbabilityMeasure (ν j) :=
    surfaceRootedWPLaw_isProbability B (gs j) (ns j) (hs j) (hpos j)
  have hTV := hA.2 gs ns hs hpos hg hDensity r
  simp only [wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] at hTV
  exact ⟨D,hD,rooted_fricke_count_mean_tendsto_of_ball_tv S.referencePeripheral Z σ
    C b hb hσ hIntrinsic k d L t D ht hD hL hBound r rfl η ν hTV⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
