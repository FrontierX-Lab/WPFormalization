import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeWaistLengthMeasure
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Borel exhaustion of cap shapes by bounded generating windows. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ENNReal
open Set Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

section Window

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedSource
open WP.V5.ActualCutFibres
open WP.V5.Local.WindowGroup WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.WindowSupport
open WP.V5.Local.AreaRootedClasses WP.V5.Local.BallBorel

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) {m : ℕ}

private def shortFrickeGenerators (N : ℕ) (ρ : TotalRepresentation S Z) : Prop :=
  ∃ (x : ℍ) (b : Fin m → Deck R.val),
    Subgroup.closure (range b) = ⊤ ∧ ∀ i, dist x (ρ.val.2.hom (b i) • x) < N

private theorem range_closure_auto (a : MulAut (Deck R.val))
    (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤) :
    Subgroup.closure (range (fun i => a (b i))) = ⊤ := by
  change Subgroup.closure (range (a.toMonoidHom ∘ b)) = ⊤
  rw [range_comp, ← MonoidHom.map_closure, hb]
  apply top_unique
  intro z _
  exact ⟨a.symm z,Subgroup.mem_top _,a.apply_symm_apply _⟩

include S Z in
private theorem shortFrickeGenerators_congr (N : ℕ) {ρ η : TotalRepresentation S Z}
    (h : TotalMarkingOrbit ρ η) :
    shortFrickeGenerators S Z (m := m) N ρ ↔ shortFrickeGenerators S Z (m := m) N η := by
  obtain ⟨_,a,_,c,hc⟩ := h
  constructor
  · rintro ⟨x,b,hb,hB⟩
    refine ⟨c⁻¹ • x,fun i => a.symm (b i),range_closure_auto a.symm b hb,fun i => ?_⟩
    rw [hc (a.symm (b i)), a.apply_symm_apply]
    rw [mul_smul,mul_smul,smul_inv_smul,(isometry_smul ℍ c⁻¹).dist_eq]
    exact hB i
  · rintro ⟨x,b,hb,hB⟩
    refine ⟨c • x,fun i => a (b i),range_closure_auto a b hb,fun i => ?_⟩
    have he : ρ.val.2.hom (a (b i)) = c * η.val.2.hom (b i) * c⁻¹ := by
      rw [hc (b i)]
      group
    rw [he,mul_smul,mul_smul,inv_smul_smul,(isometry_smul ℍ c).dist_eq]
    exact hB i

private def frickeGeneratingWindowSet (N : ℕ) : Set (TotalModuli S Z) :=
  Quot.lift (shortFrickeGenerators S Z (m := m) N)
    (fun _ _ h => propext (shortFrickeGenerators_congr S Z N h))

private theorem isOpen_frickeGeneratingWindowSet (N : ℕ) :
    IsOpen (frickeGeneratingWindowSet S Z (m := m) N) := by
  change IsOpen (Quot.lift _ _ : Quot (@TotalMarkingOrbit R n S Z) → Prop)
  apply isOpen_coinduced.mpr
  change IsOpen {ρ | shortFrickeGenerators S Z (m := m) N ρ}
  let B := {b : Fin m → Deck R.val // Subgroup.closure (range b) = ⊤}
  have hEq : {ρ | shortFrickeGenerators S Z (m := m) N ρ} =
      ⋃ (x : ℍ) (b : B), ⋂ i,
        {ρ | dist x (ρ.val.2.hom (b.val i) • x) < (N : ℝ)} := by
    ext ρ
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, shortFrickeGenerators]
    exact ⟨fun ⟨x,b,hb,h⟩ => ⟨x,⟨b,hb⟩,h⟩,fun ⟨x,b,h⟩ => ⟨x,b.val,b.property,h⟩⟩
  rw [hEq]
  apply isOpen_iUnion
  intro x
  apply isOpen_iUnion
  intro b
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (continuous_const.dist
    ((continuous_total_holonomy_eval S Z (b.val i)).smul continuous_const)) continuous_const

/-- A common generating displacement suffices even for a noncompact Borel screen. -/
def HasUniformGenerators (σ : Set (TotalModuli S Z)) : Prop :=
  ∃ N : ℕ, ∀ Γ : SurfaceGroup, groupInFrickeScreen S Z σ Γ →
    ∃ g : PSL2, generatedGroup (actualFullWindow (reframedSurface Γ g) N) =
      (reframedSurface Γ g).val.group

theorem generating_screens_exhaust (b : Fin m → Deck R.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    ∃ σ : ℕ → Set (TotalModuli S Z), Monotone σ ∧
      (∀ i, HasUniformGenerators S Z (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ := by
  classical
  let U := frickeGeneratingWindowSet S Z (m := m)
  have hCover : univ ⊆ ⋃ N : ℕ, U N := by
    intro q _
    induction q using Quot.inductionOn with
    | _ ρ =>
      let x := UpperHalfPlane.I
      let f (i : Fin m) := dist x (ρ.val.2.hom (b i) • x)
      obtain ⟨N,hN⟩ := exists_nat_gt (∑ i, f i)
      refine mem_iUnion.mpr ⟨N, x, b, hb, fun i => ?_⟩
      exact (Finset.single_le_sum (fun j _ => dist_nonneg : ∀ j ∈ Finset.univ, 0 ≤ f j)
        (Finset.mem_univ i)).trans_lt hN
  refine ⟨U, ?_, ?_, Set.eq_univ_of_univ_subset hCover⟩
  · intro j k hjk q
    induction q using Quot.inductionOn with
    | _ ρ =>
      rintro ⟨x,c,hc,h⟩
      exact ⟨x,c,hc,fun i => (h i).trans_le (Nat.cast_le.mpr hjk)⟩
  intro N
  refine ⟨?_, (isOpen_frickeGeneratingWindowSet S Z (m := m) N).measurableSet⟩
  refine ⟨N,?_⟩
  intro Γ hΓ
  have hh : ∃ x : ℍ, Subgroup.closure
      {a : PSL2 | a ∈ Γ.val.group ∧ dist x (a • x) ≤ (N : ℝ)} = Γ.val.group := by
    obtain ⟨ρ,hρ,hEq⟩ := hΓ
    obtain ⟨x,b',hb',hB⟩ := hρ
    refine ⟨x,le_antisymm ((Subgroup.closure_le Γ.val.group).mpr fun a ha => ha.1) ?_⟩
    have hG : ρ.val.2.hom.range = Γ.val.group := congrArg SubgroupState.group hEq
    have hGen : Subgroup.closure (ρ.val.2.hom '' range b') = Γ.val.group := by
      rw [← MonoidHom.map_closure, hb', Subgroup.map_top, hG]
    calc
      Γ.val.group = Subgroup.closure (ρ.val.2.hom '' range b') := hGen.symm
      _ ≤ _ := by
        apply Subgroup.closure_mono
        rintro a ⟨_,⟨i,rfl⟩,rfl⟩
        refine ⟨?_,(hB i).le⟩
        rw [← hG]
        exact ⟨b' i,rfl⟩
  obtain ⟨x,hx⟩ := hh
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq PSL2 UpperHalfPlane.I x
  refine ⟨g,?_⟩
  let C := MulAut.conj g⁻¹
  let Δ := reframedSurface Γ g
  let A := {a : PSL2 | a ∈ Γ.val.group ∧ dist x (a • x) ≤ (N : ℝ)}
  have hC : Γ.val.group.map C.toMonoidHom = Δ.val.group := reframed_group_map Γ g
  have hDisp (a : PSL2) : displacement (C a) = dist x (a • x) := by
    change dist UpperHalfPlane.I ((g⁻¹ * a * (g⁻¹)⁻¹) • UpperHalfPlane.I) = _
    rw [inv_inv, mul_smul, mul_smul, hg]
    have h := (isometry_smul ℍ g).dist_eq UpperHalfPlane.I (g⁻¹ • (a • x))
    rw [hg,smul_inv_smul] at h
    exact h.symm
  have hSet : ((actualFullWindow Δ N).atoms : Set PSL2) = C '' A := by
    ext a
    simp only [Finset.mem_coe,mem_actualFullWindow]
    constructor
    · rintro ⟨ha,hd⟩
      rw [← hC] at ha
      obtain ⟨p,hp,rfl⟩ := Subgroup.mem_map.mp ha
      exact ⟨p,⟨hp,by rwa [← hDisp]⟩,rfl⟩
    · rintro ⟨p,⟨hp,hd⟩,rfl⟩
      refine ⟨?_,by rwa [hDisp]⟩
      rw [← hC]
      exact Subgroup.mem_map.mpr ⟨p,hp,rfl⟩
  change Subgroup.closure ((actualFullWindow Δ N).atoms : Set PSL2) = _
  rw [hSet]
  change Subgroup.closure (C.toMonoidHom '' A) = Δ.val.group
  rw [← MonoidHom.map_closure, show Subgroup.closure A = Γ.val.group from hx, hC]

end Window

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
  rw [← ENNReal.ofReal_toReal hVtop, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
    positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hM''


open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.WindowGroup WP.V5.Local.BallBorel
open WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Stage1

/-- Combine the common numerical radius from a generating window
with a physically normalized core for every screened side. -/
private theorem retained_radius_of_screen_core_data
    {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
    (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))
    (hGen : HasUniformGenerators S Z σ)
    (k : ℕ) (d L t A : ℝ) (hd : 0 < d) (ht : 0 ≤ t)
    (hCore : ∀ p : WaistSideRoot, frickeScreenedSide S Z σ k d L t p →
      let H := waistSideGroup p
      ¬IsCyclic (Deck H) ∧
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≤ ENNReal.ofReal A ∧
      ∃ a : PSL2, IsPrimitiveIn H.val.group a ∧ IsAxial a ∧ hasSimpleWaistTrace H a ∧
        pslWaistLength a = pslWaistLength p.val.1.2 ∧
        frontier (coreDomain H.val.group) ⊆ translatedAxis H a) :
    ∃ D : ℝ, 0 ≤ D ∧ FrickeScreenRetainedBound S Z σ k d L t D := by
  obtain ⟨N,hN⟩ := hGen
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

section ActualFricke

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {Hgeo : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization Hgeo}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  (S : ClassicalWPTypeSource B g n hs) (Z : Set (Fin n))
  (σ : Set (TotalModuli S.referencePeripheral Z))

/-- A uniform generating window bounds the intrinsic radius
of every actual retained cap. This is the physical diameter input to (X.1). -/
theorem window_retained_bound
    (hWindow : HasUniformGenerators S.referencePeripheral Z σ) (k : ℕ) (d L t : ℝ) (hd : 0 < d)
      (ht : 0 ≤ t) :
    ∃ D : ℝ, 0 ≤ D ∧ FrickeScreenRetainedBound S.referencePeripheral Z σ k d L t D := by
  apply retained_radius_of_screen_core_data S.referencePeripheral Z σ hWindow
    k d L t (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) hd ht
  intro p hp
  let Γ := p.val.1.1
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lH := waistSideInheritedLift p l
  obtain ⟨hNC,hArea,hBorder⟩ :=
    actual_fricke_screened_cap_area_and_boundary S σ p l lH k d L t hp
  exact ⟨hNC,hArea.le,hBorder⟩

end ActualFricke

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap

section
open Set MeasureTheory Metric Filter
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal _root_.Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.WindowGroup WP.V5.Local.BallBorel WP.V5.Local.SamplingCounting
open WP.V5.Stage1 WP.V5.MeasuredGeometry WP.External.HyperbolicPacking
open WP.V5.Local.WPSource WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.External

universe v w z

theorem window_actual_wp_intrinsic_fricke_count_and_hit_tendsto_with_retained_bound
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
    {Hgeo : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization Hgeo}
    {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {g n : ℕ} {hStable : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hStable) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hWindow : HasUniformGenerators reference.referencePeripheral Y τ) (hτ : MeasurableSet τ)
    (k : ℕ) (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ D : ℝ, 0 ≤ D ∧
      FrickeScreenRetainedBound reference.referencePeripheral Y τ k d L t D ∧
      let N := intrinsicRootFrickeWaistCount reference.referencePeripheral Y τ k d L t (2*D+L)
      let μ (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
      Tendsto (fun j => ∫⁻ Γ, (N Γ : ℝ≥0∞) ∂μ j) atTop (𝓝 (∫⁻ Γ, (N Γ : ℝ≥0∞) ∂η)) ∧
      Tendsto (fun j => ((μ j) {Γ | 0 < N Γ}).toReal)
        atTop (𝓝 ((η {Γ | 0 < N Γ}).toReal)) := by
  obtain ⟨D,hD,hBound⟩ := window_retained_bound reference Y τ
    hWindow k d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators reference
  let r : ℝ≥0 := ⟨D+L+2,by positivity⟩
  obtain ⟨M,F,hF,hM,hBall⟩ := intrinsic_rooted_fricke_count_has_Borel_ball_observable
    reference.referencePeripheral Y τ C b hb hτ k d L t D ht hD hL hBound r rfl
  let ν (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
  let (j : ℕ) : IsProbabilityMeasure (ν j) :=
    surfaceRootedWPLaw_isProbability B (gs j) (ns j) (hs j) (hpos j)
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (η.map Q) := Measure.isFiniteMeasure_map η Q
  let (j : ℕ) : IsFiniteMeasure ((ν j).map Q) := Measure.isFiniteMeasure_map (ν j) Q
  have hTV := hA.2 gs ns hs hpos hg hDensity r
  simp only [wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] at hTV
  refine ⟨D,hD,hBound,?_ ,?_⟩
  · have h :=
    WP.V5.Local.ConformalWitness.BadCapMultiplicity.bounded_count_mean_tendsto_of_totalVariation
      F hF M hM (η.map Q) (fun j => (ν j).map Q) hTV
    have hF' : Measurable (fun c => (F c : ℝ≥0∞)) :=
      (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hF
    simpa only [lintegral_map hF' (measurable_quotientBall C r),Q,hBall] using h
  · let U := {c : CompactGHP | 0 < F c}
    have hU : MeasurableSet U := measurableSet_lt measurable_const hF
    have hLim : Tendsto (fun j => (((ν j).map Q) U).toReal) atTop (𝓝 (((η.map Q) U).toReal))
      := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hTV ε hε] with j hj
      rw [Real.dist_eq]
      exact (event_le_totalVariationDistance ((ν j).map Q) (η.map Q) U hU).trans_lt
        (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (totalVariationDistance_nonneg _ _)]
          using hj)
    have hEvent : Q ⁻¹' U =
        {Γ | 0 < intrinsicRootFrickeWaistCount reference.referencePeripheral Y τ k d L t (2*D+L)
          Γ} :=
      Set.ext fun Γ => by simp only [mem_preimage,U,mem_ofPred_eq,Q,hBall]
    simpa only [Measure.map_apply (measurable_quotientBall C r) hU,hEvent,Q,ν] using hLim

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw WP.V5.Local.SurfaceRooting
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

universe v w z

theorem window_actual_wp_native_accepted_cap_count_and_hit_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
    {Hgeo : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization Hgeo}
    {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {j : ℕ} {hStable : WP.Stable 0 (j + 3)}
    (ref : ClassicalWPTypeSource B 0 (j + 3) hStable) (Z : Set (Fin (j + 3)))
    (σ : Set (TotalModuli ref.referencePeripheral Z)) (C : QuotientClassicalGeometry)
    (hWindow : HasUniformGenerators ref.referencePeripheral Z σ) (hσ : MeasurableSet σ)
    (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam)) :
    let N := nativeOpenCapRootCount (fun p =>
      groupInIntrinsicFrickeScreen ref.referencePeripheral Z σ (waistSideGroup p) ∧
        ¬waistSideDeepCusp p t) j d L
    let μ (i : ℕ) := surfaceRootedWPLaw B (gs i) (ns i) (hs i)
    Tendsto (fun i => ∫⁻ Γ, N Γ ∂μ i) atTop (𝓝 (∫⁻ Γ, N Γ ∂η)) ∧
      Tendsto (fun i => ((μ i) {Γ | 0 < N Γ}).toReal)
        atTop (𝓝 ((η {Γ | 0 < N Γ}).toReal)) := by
  obtain ⟨D,_,hBound,hMean,hHit⟩ :=
    window_actual_wp_intrinsic_fricke_count_and_hit_tendsto_with_retained_bound
    B ref Z σ C hWindow hσ (j+2) d L t hd hL ht lam η hA gs ns hs hpos hg hDensity
  let N := intrinsicRootFrickeWaistCount ref.referencePeripheral Z σ (j+2) d L t (2*D+L)
  have hCount (Γ : SurfaceGroup) : nativeOpenCapRootCount (fun p =>
      groupInIntrinsicFrickeScreen ref.referencePeripheral Z σ (waistSideGroup p) ∧
        ¬waistSideDeepCusp p t) j d L Γ = (N Γ : ℝ≥0∞) :=
    native_accepted_cap_root_count_eq_intrinsic_screen ref Z σ Γ
      (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2) d L t D ht hBound
  dsimp only
  simpa only [hCount, Nat.cast_pos] using And.intro hMean hHit

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped MatrixGroups ENNReal NNReal _root_.Topology


namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Local.Statements
open WP.V5.Local.ParabolicMean WP.V5.Local.InvariantLaw WP.V5.Local.FN WP.V5.MeasuredGeometry
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex WP.V5.RootRegularity

universe v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j + 3))
  (Jcap : JointBorderedTypeSource (S.typeSource 0 (j + 3) hCap) (oneWaistFace (j + 2)))
  (σ : Set (TotalModuli (W.typeData 0 (j + 3) hCap).referencePeripheral (oneWaistFace (j + 2))))

local notation "R" => W.typeData 0 (j + 3) hCap
local notation "ref" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j + 3) hCap)
local notation "Z" => oneWaistFace (j + 2)

set_option maxHeartbeats 2300000 in
-- The integral uses the original fixed-length kernel and its finite area.
open scoped Classical in
private theorem local_screened_marked_integral_ne_top (lam : ℝ) (hlam : 0 ≤ lam) (d L t : ℝ) :
    originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
      (originalScreenedCapMarkTest R σ d L t) ≠ ⊤ := by
  let μ := orderedLengthMeasure 1 L
  let : IsFiniteMeasure μ := finite_orderedLengthMeasure 1 L
  let ρ := localCapWaistDensity P G lam j
  let C := ENNReal.ofReal (localFiniteCapArea j)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
    ((local_cap_waist_density_continuousOn P G lam hlam j).mono
      (Icc_subset_Ici_self : Icc 0 L ⊆ Ici 0))).bddAbove
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal B * C * μ univ)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (measure_lt_top μ univ)).ne ?_
  rw [originalCapMarkedIntegral, ← lintegral_const (μ := μ)]
  apply lintegral_mono_ae
  have hBox : ∀ᵐ x ∂μ, x ∈ physicalBox 1 L := ae_restrict_mem (measurableSet_physicalBox 1 L)
  filter_upwards [hBox] with x hx
  refine mul_le_mul (ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem ρ ⟨(x.property 0).le, hx 0⟩)))
    ?_ zero_le zero_le
  let : IsProbabilityMeasure (originalCapMarkMeasure Jcap (oneWaistLengthFace (j + 2) x)) :=
    original_cap_mark_measure_probability Jcap _
  refine (lintegral_mono (g := fun _ => C) (fun Y => ?_)).trans_eq (by simp)
  unfold originalScreenedCapMarkTest Set.indicator
  split_ifs
  · exact tsub_le_self
  · exact zero_le

set_option maxHeartbeats 2300000 in
-- The expectation limit compares two actual quotient and frame integrals.
open scoped Classical in
/-- On the original annealed limiting rooted law, a window-screened
cap count has the same marked expectation computed from (X.2). -/
theorem window_actual_limit_native_screened_expectation_eq_marked_integral
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hWindow : HasUniformGenerators ref Z σ) (hσ : MeasurableSet σ)
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    let N := nativeOpenCapRootCount
      (fun p => groupInIntrinsicFrickeScreen ref Z σ (waistSideGroup p) ∧
        ¬waistSideDeepCusp p t) j d L
    (∫⁻ Γ, N Γ ∂η) =
      originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
        (originalScreenedCapMarkTest R σ d L t) := by
  let N := nativeOpenCapRootCount
    (fun p => groupInIntrinsicFrickeScreen ref Z σ (waistSideGroup p) ∧
      ¬waistSideDeepCusp p t) j d L
  let J := originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
    (originalScreenedCapMarkTest R σ d L t)
  obtain ⟨m, b, hb⟩ := exists_actual_fricke_reference_generators R
  obtain ⟨D, hD, hBound⟩ :=
    window_retained_bound R Z σ hWindow (j + 2) d L t hd ht
  let r : ℝ≥0 := ⟨D + L + 2, by positivity⟩
  obtain ⟨M, F, _, hM, hBall⟩ :=
    intrinsic_rooted_fricke_count_has_Borel_ball_observable ref Z σ C b hb hσ
    (j + 2) d L t D ht hD hL hBound r rfl
  have hPoint (Γ : SurfaceGroup) : N Γ ≤ (M : ℝ≥0∞) := by
    have hCount := native_accepted_cap_root_count_eq_intrinsic_screen R Z σ Γ
      (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2) d L t D ht hBound
    dsimp only [N]
    rw [hCount, ← hBall Γ]
    exact Nat.cast_le.mpr (hM _)
  have hN : (∫⁻ Γ, N Γ ∂η) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M)
      ((lintegral_mono hPoint).trans_eq (by simp))
  have hJ : J ≠ ⊤ := local_screened_marked_integral_ne_top A hc W S j hCap Jcap σ lam hlam.le d L
    t
  have hNative := (window_actual_wp_native_accepted_cap_count_and_hit_tendsto SB R Z σ C
    hWindow hσ d L t hd hL ht lam η hA gs ns hs hpos hg hDensity).1
  have hTest := actual_wp_native_screened_expectation_marked_tendsto A hc W S j hCap Jcap σ hσ b
    hb
    gs ns hs hg lam hlam hDensity d L t hL ht
  change (∫⁻ Γ, N Γ ∂η) = J
  have hReal : (∫⁻ Γ, N Γ ∂η).toReal = J.toReal :=
    tendsto_nhds_unique ((ENNReal.continuousAt_toReal hN).tendsto.comp hNative) hTest
  exact (ENNReal.ofReal_toReal hN).symm.trans
    ((congrArg ENNReal.ofReal hReal).trans (ENNReal.ofReal_toReal hJ))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped MatrixGroups ENNReal _root_.Topology UpperHalfPlane


namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Local.Statements
open WP.V5.Local.ParabolicMean WP.V5.Local.InvariantLaw WP.V5.Local.FN WP.V5.MeasuredGeometry
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex WP.V5.RootRegularity WP.V5.Local.CutSlot
open WP.V5.GenuineChildCut WP.V5.ActualCutFibres
open WP.V5.ActualSupportRegularity WP.Topology.StandardOrientable

universe v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j + 3))
  (Jcap : JointBorderedTypeSource (S.typeSource 0 (j + 3) hCap) (oneWaistFace (j + 2)))

local notation "R" => W.typeData 0 (j + 3) hCap
local notation "ref" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j + 3) hCap)
local notation "Z" => oneWaistFace (j + 2)
local notation "Marks" => TotalModuli ref Z

set_option maxHeartbeats 2600000 in
-- The two monotone limits retain the actual cap geometry and its measured cusp frame.
open scoped Classical in
include W S hCap in
/-- On the actual annealed infinite-area planar surface, the unscreened
fixed-type root expectation is exactly full cap area times (X.2) in
the original positive length interval. -/
theorem window_actual_limit_native_cap_expectation_eq_full_intensity
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (B : Set K) (g m : ℕ), Nonempty (PairModel K B g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (d L : ℝ) (hd : 0 < d) (hL : 0 ≤ L) :
    (∫⁻ Γ, nativeOpenCapRootCount (fun _ => True) j d L Γ ∂η) =
      ENNReal.ofReal (localFiniteCapArea j) *
        ∫⁻ x : PositiveLengths 1, if x.val 0 ∈ Icc d L then
          ENNReal.ofReal (localCapWaistDensity P G lam j (x.val 0))
          else 0 ∂orderedLengthMeasure 1 L := by
  let Jcap := S.joint 0 (j + 3) hCap Z
  obtain ⟨m, b, hb⟩ := exists_actual_fricke_reference_generators R
  obtain ⟨σ, hMono, hSets, hExhaust⟩ := generating_screens_exhaust ref Z b hb
  let accepts (i : ℕ) (p : WaistSideRoot) :=
    groupInIntrinsicFrickeScreen ref Z (σ i) (waistSideGroup p) ∧ ¬waistSideDeepCusp p (i : ℝ)
  let N (i : ℕ) := nativeOpenCapRootCount (accepts i) j d L
  have hMeas (i : ℕ) : Measurable (N i) := by
    apply measurable_nativeOpenCapRootCount
    have hShape : MeasurableSet {p | groupInIntrinsicFrickeScreen ref Z (σ i) (waistSideGroup p)}
      :=
      (measurableSet_groupInIntrinsicFrickeScreen ref Z (σ i) b hb (hSets i).2).preimage
        measurable_waistSideGroup
    let depthCoordinates (p : WaistSideRoot) := ((waistSideGroup p, p.val.2),(i : ℝ))
    have hCoordinates : Measurable depthCoordinates :=
      (measurable_waistSideGroup.prodMk (measurable_snd.comp measurable_subtype_coe)).prodMk
        measurable_const
    have hDepth : MeasurableSet {p | waistSideDeepCusp p (i : ℝ)} :=
      measurableSet_groupDeepCusp.preimage hCoordinates
    exact hShape.inter hDepth.compl
  have hMon : Monotone N := by
    intro i k hik Γ
    exact nativeOpenCapRootCount_mono
      (fun p h => ⟨groupInIntrinsicFrickeScreen_mono ref Z (hMono hik) _ h.1,
        not_waistSideDeepCusp_mono (Nat.cast_le.mpr hik) _ h.2⟩) j d L Γ
  calc
    _ = ∫⁻ Γ, ⨆ i, N i Γ ∂η := by
      apply lintegral_congr_ae
      filter_upwards [hGeo] with Γ hΓ
      exact native_cap_root_count_eq_sup_compact_fricke_depth W hCap Γ
        (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2) hΓ.1 hΓ.2
        σ hMono hExhaust d L
    _ = ⨆ i, ∫⁻ Γ, N i Γ ∂η := lintegral_iSup hMeas hMon
    _ = ⨆ i, originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
        (originalScreenedCapMarkTest R (σ i) d L (i : ℝ)) := by
      congr 1
      funext i
      exact window_actual_limit_native_screened_expectation_eq_marked_integral A hc W S j hCap
        Jcap (σ i)
        C η (hSets i).1 (hSets i).2 lam hlam hA gs ns hs hpos hg hDensity
        d L i hd hL (Nat.cast_nonneg _)
    _ = _ := original_cap_marked_integral_sup_eq_full_area A hc W S j hCap Jcap σ hMono
      (fun i => (hSets i).2) hExhaust b hb lam hlam.le d L

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped MatrixGroups ENNReal _root_.Topology


namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Local.Statements
open WP.V5.Local.ParabolicMean WP.V5.Local.InvariantLaw WP.V5.Local.FN WP.V5.MeasuredGeometry
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex WP.V5.RootRegularity WP.V5.Local.CutSlot
open WP.V5.GenuineChildCut WP.Topology.StandardOrientable

universe v w z

open scoped Classical in
private theorem native_open_cap_root_count_antitone_lower
    (ok : WaistSideRoot → Prop) (j : ℕ) (L : ℝ) (Γ : SurfaceGroup) :
    Antitone (fun d : ℝ => nativeOpenCapRootCount ok j d L Γ) := by
  intro d d' hd
  unfold nativeOpenCapRootCount
  refine iSup_mono fun m => ?_
  split_ifs with hA hB hB
  · exact le_rfl
  · exfalso
    obtain ⟨a, ha, hDistinct⟩ := hA
    refine hB ⟨a, fun i => ?_, hDistinct⟩
    obtain ⟨p, hp, hPrim, hSimple, hSep, hLen, hC, hArea, hAccept⟩ := ha i
    exact ⟨p, hp, hPrim, hSimple, hSep,⟨hd.trans hLen.1, hLen.2⟩, hC, hArea, hAccept⟩
  · exact zero_le
  · exact le_rfl

open scoped Classical in
private def capLowerCutoff (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

open scoped Classical in
private theorem cap_lower_cutoff_pos (i : ℕ) : 0 < capLowerCutoff i := by
  unfold capLowerCutoff; positivity

open scoped Classical in
private theorem cap_lower_cutoff_antitone : Antitone capLowerCutoff := by
  intro i k hik
  apply one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
  have hk : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
  linarith only [hk]

open scoped Classical in
private theorem cap_lower_cutoff_tendsto : Tendsto capLowerCutoff atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j + 3))

local notation "R" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j + 3) hCap)
local notation "Marks" => TotalModuli R (oneWaistFace (j + 2))

set_option maxHeartbeats 2300000 in
-- The rooted expectation uses the original joint area and cap intensity measures.
open scoped Classical in
include W S hCap in
/-- The unscreened original rooted expectation for the entire physical
waist interval, with the exact cap area factor in the first line of (X.3). -/
theorem window_actual_limit_native_cap_root_expectation_eq_area_times_intensity
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (B : Set K) (g m : ℕ), Nonempty (PairModel K B g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ Γ, nativeOpenCapRootCount (fun _ => True) j 0 L Γ ∂η) =
      ENNReal.ofReal (localFiniteCapArea j) *
        ∫⁻ x : PositiveLengths 1, ENNReal.ofReal (localCapWaistDensity P G lam j (x.val 0))
          ∂orderedLengthMeasure 1 L := by
  let μ := orderedLengthMeasure 1 L
  let ρ (x : PositiveLengths 1) := ENNReal.ofReal (localCapWaistDensity P G lam j (x.val 0))
  let f (i : ℕ) (x : PositiveLengths 1) := if x.val 0 ∈ Icc (capLowerCutoff i) L then ρ x else 0
  let N (i : ℕ) := nativeOpenCapRootCount (fun _ => True) j (capLowerCutoff i) L
  have hN (i : ℕ) : Measurable (N i) :=
    measurable_nativeOpenCapRootCount _ (by
        simp only [Set.ofPred_true]; exact MeasurableSet.univ) j _ L
  have hMon : Monotone N := fun i k hik Γ =>
    native_open_cap_root_count_antitone_lower _ j L Γ (cap_lower_cutoff_antitone hik)
  have hv : Continuous (fun x : PositiveLengths 1 => x.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp
    ((local_cap_waist_density_continuousOn P G lam hlam.le j).comp_continuous hv
      (fun x => (x.property 0).le)).measurable
  have hf (i : ℕ) : Measurable (f i) :=
    Measurable.ite (measurableSet_Icc.preimage hv.measurable) hρ measurable_const
  have hF : Monotone f := by
    intro i k hik x
    unfold f
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact (h₂ ⟨(cap_lower_cutoff_antitone hik).trans h₁.1, h₁.2⟩).elim
    · exact zero_le
    · exact le_rfl
  have hSup : (∫⁻ x, ⨆ i, f i x ∂μ) = ∫⁻ x, ρ x ∂μ := by
    apply lintegral_congr_ae
    have hBox : ∀ᵐ x ∂μ, x ∈ physicalBox 1 L := ae_restrict_mem (measurableSet_physicalBox 1 L)
    filter_upwards [hBox] with x hx
    apply le_antisymm
    · exact iSup_le fun i => by unfold f; split_ifs <;> simp only [le_refl, zero_le]
    · obtain ⟨i, hi⟩ := (cap_lower_cutoff_tendsto.eventually_lt_const (x.property 0)).exists
      exact le_iSup_of_le i (by rw [show f i x = ρ x from ite_eq_left ⟨hi.le, hx 0⟩])
  calc
    _ = ∫⁻ Γ, ⨆ i, N i Γ ∂η :=
      lintegral_congr (native_open_cap_root_count_eq_sup_positive_cutoff _ j L)
    _ = ⨆ i, ∫⁻ Γ, N i Γ ∂η := lintegral_iSup hN hMon
    _ = ⨆ i, ENNReal.ofReal (localFiniteCapArea j) * (∫⁻ x, f i x ∂μ) := by
      congr 1
      funext i
      exact window_actual_limit_native_cap_expectation_eq_full_intensity A hc W S j hCap C η lam
        hlam
        hA hGeo gs ns hs hpos hg hDensity (capLowerCutoff i) L (cap_lower_cutoff_pos i) hL
    _ = _ := by rw [← ENNReal.mul_iSup, ← lintegral_iSup hf hF, hSup]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped MatrixGroups ENNReal _root_.Topology UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.Local.ParabolicMean
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.RawFibre WP.Topology.StandardOrientable
open WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw WP.V5.Stage1.NativeQuotient

universe v w z

private theorem nativeCapWaistIntensity_apply_nonnegative_prefix
    (η : Measure SurfaceGroup) (j : ℕ) (L : ℝ) :
    nativeCapWaistIntensity η j (Iic L) =
      (ENNReal.ofReal (localFiniteCapArea j))⁻¹ *
        ∫⁻ Γ, nativeOpenCapRootCount (fun _ => True) j 0 L Γ ∂η := by
  have hInt : Iic L ∩ Ici 0 = Icc 0 L := by
    ext x
    exact and_comm
  rw [nativeCapWaistIntensity, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply measurableSet_Iic (measurable_nativeRootedCapWaistLengthMeasure
      j).aemeasurable]
  congr 1
  apply lintegral_congr
  intro Γ
  rw [← nativeRootedCapWaistLengthMeasure_nonneg_only Γ j (Iic L) measurableSet_Iic, hInt]
  simpa only [univ_inter,mem_univ] using
    nativeRootedCapWaistLengthMeasure_apply_window Γ j univ MeasurableSet.univ 0 L

private theorem nativeCapWaistIntensity_negative_prefix
    (η : Measure SurfaceGroup) (j : ℕ) {L : ℝ} (hL : L < 0) :
    nativeCapWaistIntensity η j (Iic L) = 0 := by
  rw [nativeCapWaistIntensity, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply measurableSet_Iic (measurable_nativeRootedCapWaistLengthMeasure
      j).aemeasurable]
  have hEmpty : Iic L ∩ Ici 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun x hx => (hL.trans_le hx.2).not_ge hx.1)
  simp_rw [← nativeRootedCapWaistLengthMeasure_nonneg_only _ j (Iic L) measurableSet_Iic, hEmpty]
  simp only [measure_empty,lintegral_zero,mul_zero]

private theorem cap_density_apply_prefix (f : ℝ → ℝ≥0∞) (L : ℝ) :
    ((volume.restrict (Ioi 0)).withDensity f) (Iic L) = ∫⁻ l in Ioc 0 L, f l := by
  rw [withDensity_apply f measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hInt : Iic L ∩ Ioi 0 = Ioc 0 L := by
    ext x
    exact and_comm
  rw [hInt]

private theorem original_cap_density_prefix_finite {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry P) (lam : ℝ) (hlam : 0 ≤ lam) (j : ℕ) (L : ℝ) :
    (∫⁻ l in Ioc 0 L, ENNReal.ofReal (localCapWaistDensity P G lam j l)) ≠ ∞ := by
  have hCompact : IsCompact (localCapWaistDensity P G lam j '' Icc 0 (max L 0)) :=
    isCompact_Icc.image_of_continuousOn
      ((local_cap_waist_density_continuousOn P G lam hlam j).mono Icc_subset_Ici_self)
  obtain ⟨M,hM⟩ := hCompact.bddAbove
  have hBound :
      (∫⁻ l in Ioc 0 L, ENNReal.ofReal (localCapWaistDensity P G lam j l)) ≤
        ∫⁻ _l in Ioc 0 L, ENNReal.ofReal M := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    exact ENNReal.ofReal_le_ofReal (hM ⟨l,⟨hl.1.le,hl.2.trans (le_max_left L 0)⟩,rfl⟩)
  apply ne_of_lt (lt_of_le_of_lt hBound ?_)
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top



variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j + 3))

include W S hCap in
/-- Equation (X.2) as an equality of measures for every original fixed
cap type. The random counting measure is on the actual limiting surface,
using the same intrinsic planar side and unoriented waist as the screens. -/
theorem window_actual_x2_native_cap_intensity_eq_density
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (B : Set K) (g m : ℕ), Nonempty (PairModel K B g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam)) :
    nativeCapWaistIntensity η j =
      (volume.restrict (Ioi 0)).withDensity (fun L => ENNReal.ofReal (localCapWaistDensity P G
        lam j L)) := by
  let f (L : ℝ) := ENNReal.ofReal (localCapWaistDensity P G lam j L)
  let ν : Measure ℝ := (volume.restrict (Ioi 0)).withDensity f
  let μ := nativeCapWaistIntensity η j
  have hPrefix (L : ℝ) : μ (Iic L) = ν (Iic L) := by
    rw [cap_density_apply_prefix]
    by_cases hL : 0 ≤ L
    · rw [nativeCapWaistIntensity_apply_nonnegative_prefix,
        window_actual_limit_native_cap_root_expectation_eq_area_times_intensity A hc W S j hCap C
          η
          lam hlam hA hGeo gs ns hs hpos hg hDensity L hL,
        original_one_waist_lintegral_eq_scalar L f, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr
          (show 0 < localFiniteCapArea j by unfold localFiniteCapArea; positivity)).ne'
          ENNReal.ofReal_ne_top, one_mul]
    · rw [nativeCapWaistIntensity_negative_prefix η j (lt_of_not_ge hL),
        Ioc_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
  have hν (b : ℝ) : ν (Iic b) ≠ ∞ := by
    rw [cap_density_apply_prefix]
    exact original_cap_density_prefix_finite G lam hlam.le j b
  change μ = ν
  symm
  apply Measure.ext_of_Ioc' ν μ
  · intro a b _
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (μ := ν) Ioc_subset_Iic_self)
      (lt_top_iff_ne_top.mpr (hν b)))
  · intro a b hab
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hν a),
      measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
        (by rw [hPrefix]; exact hν a),
      hPrefix a, hPrefix b]


open WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw WP.V5.Stage1.NativeQuotient

/-- The same original annealed and quenched positive-density WP law
realizes the per-area intensity for every finite cusp count. Its
almost-sure planarity and infinite area follow from the proved limit law. -/
theorem window_exists_original_wp_irs_with_native_cap_waist_intensity
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
    {H : HyperbolicCurveGeometry.{0, v, w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0, v, w, z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry
        η) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry
        η) ∧
      ∀ j : ℕ, nativeCapWaistIntensity η j =
        (volume.restrict (Ioi 0)).withDensity (fun L => ENNReal.ofReal (localCapWaistDensity P G
          lam j L)) := by
  obtain ⟨_,_,η,hη⟩ := JointPrintedFamily.exists_same_actual_joint_full_printed_factorial_family
    A T AC SB W0 MI S quotientClassicalGeometry
  let p : {l : ℝ // 0 < l} := ⟨lam,hlam⟩
  obtain ⟨hProb,_,hIRS,_,hAnnealed,_,hQuenched,hGeo,_,_⟩ := hη p
  let _ := hProb
  obtain ⟨gs,ns,hs,hpos,hg,hDensity⟩ := exists_positive_wp_density_sequence P G lam hlam.le
  refine ⟨η p,hProb,hIRS,hAnnealed,hQuenched,?_⟩
  intro j
  have hCap : WP.Stable 0 (j + 3) := by unfold WP.Stable; omega
  exact window_actual_x2_native_cap_intensity_eq_density A AC.complete_domain W0 S j hCap
    quotientClassicalGeometry (η p) lam hlam hAnnealed (hGeo.mono (fun Γ hΓ => ⟨hΓ.2,hΓ.1⟩))
    gs ns hs hpos hg hDensity

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
end

section
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.FN
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry
open WP.V5.Local.ParabolicMean WP.RandomGeometry WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.InvariantLaw

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- An increasing sequence of bounded-generator screens gives nested
counts on the original limiting law and one uniform sharp expectation bound.
The retained window budgets can be chosen to diverge. -/
theorem window_nested_fricke_mean
    (T : MulticurveTopology.{0, v, w, z} G H) (MI : MirzakhaniIntegration G H T)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hpos : ∀ m, G.wpMeasure (gs m) (ns m) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hdens : Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 lam))
    (hAnnealed : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (j : ℕ) {hst : WP.Stable 0 (j + 3)}
    (ref : ClassicalWPTypeSource SB 0 (j + 3) hst)
    (Z : Set (Fin (j + 3))) (σ : ℕ → Set (TotalModuli ref.referencePeripheral Z))
    (hWindow : ∀ i, HasUniformGenerators ref.referencePeripheral Z (σ i)) (hσ : ∀ i,
      MeasurableSet (σ i))
    (hσMono : Monotone σ)
    (d t : ℕ → ℝ) (L : ℝ) (hd : ∀ i, 0 < d i) (hL : 0 ≤ L) (ht : ∀ i, 0 ≤ t i)
    (hdAnti : Antitone d) (htMono : Monotone t) :
    ∃ (D : ℕ → ℝ) (r : ℕ → ℝ≥0) (N : ℕ → CompactGHP → ℕ),
      (∀ i : ℕ, (i : ℝ) ≤ D i) ∧ (∀ i, (r i : ℝ) = D i + L + 2) ∧
      (∀ i, Measurable (N i)) ∧
      (∀ i Γ, N i (quotientBall C Γ (r i)) =
        intrinsicRootFrickeWaistCount ref.referencePeripheral Z (σ i) (j + 2)
          (d i) L (t i) (2 * D i+L) Γ) ∧
      (∀ Γ, Monotone (fun i => N i (quotientBall C Γ (r i)))) ∧
      (∀ i, (∫⁻ Γ, (N i (quotientBall C Γ (r i)) : ℝ≥0∞) ∂η) ≤
        ENNReal.ofReal (localFiniteCapArea j * ∫ x in 0..L, localCapWaistDensity P G lam j x))
          := by
  have hStage (i : ℕ) := window_retained_bound ref Z (σ i)
    (hWindow i) (j + 2) (d i) L (t i) (hd i) (ht i)
  choose D₀ hD₀ hBound using hStage
  let D : ℕ → ℝ := Nat.rec (max 0 (D₀ 0))
    (fun i last => max last (max (i+1 : ℝ) (D₀ (i+1))))
  have hBase (i : ℕ) : D₀ i ≤ D i := by
    cases i with
    | zero => exact le_max_right _ _
    | succ i => exact (le_max_right _ _).trans (le_max_right _ _)
  have hBudget (i : ℕ) : (i : ℝ) ≤ D i := by
    cases i with
    | zero =>
      rw [Nat.cast_zero]
      exact le_max_left _ _
    | succ i =>
      rw [Nat.cast_succ]
      exact (le_max_left _ _).trans (le_max_right _ _)
  have hMono : Monotone D := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have hEach (i : ℕ) := actual_intrinsic_fricke_screen_ball_mean_le T MI W0 S C η gs ns hs
    hpos hg lam hlam hdens hAnnealed j ref Z (σ i) (hσ i) (d i) L (t i) (D i) hL (ht i)
    ((hD₀ i).trans (hBase i)) (fun p hp x hx => (hBound i p hp x hx).trans (hBase i))
  choose r N hr hN hRead hMean using hEach
  refine ⟨D,r,N,hBudget,hr,hN,hRead,?_,hMean⟩
  intro Γ i i' hi
  change N i (quotientBall C Γ (r i)) ≤ N i' (quotientBall C Γ (r i'))
  rw [hRead,hRead]
  exact intrinsicRootFrickeWaistCount_mono ref.referencePeripheral Z (hσMono hi)
    (hdAnti hi) (htMono hi) (by linarith [hMono hi]) Γ

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap


end

section
open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology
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
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Local.AreaRootedClasses
open WP.V5.Local.QuotientMassTransport

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

private theorem capTypeStable (j : ℕ) : WP.Stable 0 (j + 3) := by
  unfold WP.Stable
  omega


private abbrev CapFricke (W0 : ClassicalWPSource SB) (j : ℕ) :=
  TotalModuli (W0.typeData 0 (j + 3) (capTypeStable j)).referencePeripheral (oneWaistFace (j + 2))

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
      (W0.typeData 0 (j + 3) (capTypeStable j)).referencePeripheral (oneWaistFace (j + 2)) (σ i)
        (j + 2)
      (1 / ((i : ℝ) + 1)) L (i : ℝ) (2 * D i+L) Γ b.val := by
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
  have hK' : k = j + 2 := by
    have h := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hReal
    have he : (k : ℝ) = (j : ℝ)+2 := by linarith
    exact_mod_cast he
  subst k
  have hPoint : ∃ i, groupInFrickeScreen
      (W0.typeData 0 (j + 3) (capTypeStable j)).referencePeripheral (oneWaistFace (j + 2))
      (σ i) (waistSideGroup p) := by
    have hMem : (Quot.mk _ ρ : CapFricke W0 j) ∈ ⋃ i, σ i := by rw [hExhaust]; exact mem_univ _
    obtain ⟨i,hi⟩ := mem_iUnion.mp hMem
    exact ⟨i,ρ,hi,hρ⟩
  exact eventually_intrinsicRootFrickeWaist_of_exhausted_class _ _ σ hMono Γ l b.val p rfl
    (j + 2) L D hD b.property.1 hSimple (actual_finite_waist_side_separates p l b.property.1
      hSimple hInfinite hFinite)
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
      intrinsicRootFrickeWaistCount (W0.typeData 0 (j + 3) (capTypeStable j)).referencePeripheral
        (oneWaistFace (j + 2)) (σ j i) (j + 2) (1 / ((i : ℝ) + 1)) (h * localFiniteCapArea j)
        (i : ℝ) (2 * D j i + h * localFiniteCapArea j) Δ) (q : OrbitSurface Γ) :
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
      _ = g⁻¹ • (g • UpperHalfPlane.I) := congrArg (g⁻¹ • ·) (FrameArea.uprightFrame_smul_I
        x).symm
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
    h j _ _ (σ j) (fun i => 1 / ((i : ℝ) + 1)) (fun i => i) (fun i => 2 * D j i+h *
      localFiniteCapArea j)
    (exact_cap_hits_nested_fricke W0 Δ lΔ j hInfiniteΔ hPlanΔ (σ j) (hMono j) (hExhaust j)
      (h * localFiniteCapArea j) (D j) (hD j))

/-- The original positive-density WP law satisfies (X.3) and (X.4)
with the same physical cap family and the original area normalization.
The screen is supplied by the generating displacement exhaustion. -/
theorem window_bad_cap_moment_and_anchor
    (T : MulticurveTopology.{0, v, w, z} G H) (MI : MirzakhaniIntegration G H T)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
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
        Real.exp (-(capSubcriticalExponent lam - 2 * Real.pi * h)*((j : ℝ)+2))
      let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h)
        (root Γ)
      let M := ∫⁻ Γ, count Γ ∂η
      AEMeasurable count η ∧ M ≤ ENNReal.ofReal (∑' j, f j) ∧
        M ≤ ENNReal.ofReal (K*h ^ 2*(∑' j, w j)) ∧ M < ⊤ ∧
        ∀ᵐ Γ ∂η, ∀ Y : Set (OrbitSurface Γ), area Γ Y ≠ 0 →
          let F := {E ∈ nativePSLBadGeodesicCaps Γ (lifts Γ) h | Y ⊆ E}
          F.Finite ∧ sSup (area Γ '' F) < ⊤ := by
  classical
  obtain ⟨K,hK,hTail⟩ := actual_bad_cap_integrated_density_tail P G lam hlam
  refine ⟨K,hK,?_⟩
  intro h hh hH
  have hScreen (j : ℕ) : ∃ σ : ℕ → Set (CapFricke W0 j), Monotone σ ∧
      (∀ i, HasUniformGenerators (W0.typeData 0 (j + 3) (capTypeStable j)).referencePeripheral
        (oneWaistFace (j + 2)) (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ := by
    let V := W0.typeData 0 (j + 3) (capTypeStable j)
    obtain ⟨m, b, hb⟩ := exists_actual_fricke_reference_generators V
    exact generating_screens_exhaust V.referencePeripheral (oneWaistFace (j + 2)) b hb
  choose σ hσMono hσReg hσUnion using hScreen
  let d (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  let t (i : ℕ) : ℝ := i
  let L (j : ℕ) := h * localFiniteCapArea j
  have hdAnti : Antitone d := by
    intro i j hij
    dsimp [d]
    gcongr
  have hEach (j : ℕ) := window_nested_fricke_mean T MI W0 S C η gs ns hs hpos hg lam hlam
    hdens hAnnealed j (W0.typeData 0 (j + 3) (capTypeStable j)) (oneWaistFace (j + 2)) (σ j)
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
  let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h)
    (root Γ)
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
      (W0.typeData 0 (j + 3) (capTypeStable j)) (oneWaistFace (j + 2)) (σ j i)
      (d i) (t i) (2 * D j i+L j)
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
theorem window_bad_cap_moment_eq_intensity_sum
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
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
    let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h)
      (root Γ)
    AEMeasurable count η ∧
    (∫⁻ Γ, count Γ ∂η) =
      ∑' j : ℕ, ENNReal.ofReal (localFiniteCapArea j) *
        ∫⁻ L in Ioc 0 (h * localFiniteCapArea j),
          ENNReal.ofReal (localCapWaistDensity P G lam j L) := by
  let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h)
    (root Γ)
  let d (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  let L (j : ℕ) := h * localFiniteCapArea j
  let N (j : ℕ) := nativeOpenCapRootCount (fun _ => True) j 0 (L j)
  let ref (j : ℕ) := (W0.typeData 0 (j + 3) (capTypeStable j)).referencePeripheral
  have hd (i : ℕ) : 0 < d i := by dsimp [d]; positivity
  have hL (j : ℕ) : 0 ≤ L j := by dsimp [L,localFiniteCapArea]; positivity
  have hScreen (j : ℕ) : ∃ σ : ℕ → Set (CapFricke W0 j), Monotone σ ∧
      (∀ i, HasUniformGenerators (W0.typeData 0 (j + 3) (capTypeStable j)).referencePeripheral
        (oneWaistFace (j + 2)) (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ := by
    let V := W0.typeData 0 (j + 3) (capTypeStable j)
    obtain ⟨m, b, hb⟩ := exists_actual_fricke_reference_generators V
    exact generating_screens_exhaust V.referencePeripheral (oneWaistFace (j + 2)) b hb
  choose σ hσMono hσReg hσUnion using hScreen
  let accepts (j i : ℕ) (p : WaistSideRoot) :=
    groupInIntrinsicFrickeScreen (ref j) (oneWaistFace (j + 2)) (σ j i) (waistSideGroup p) ∧
      ¬waistSideDeepCusp p (i : ℝ)
  have hEach (j i : ℕ) : ∃ (D : ℝ) (r : ℝ≥0) (F : CompactGHP → ℕ),
      (i : ℝ) ≤ D ∧
      (∀ Γ, F (quotientBall C Γ r) =
        intrinsicRootFrickeWaistCount (ref j) (oneWaistFace (j + 2)) (σ j i)
          (j + 2) (d i) (L j) i (2 * D+L j) Γ) ∧
      ∀ Γ, nativeOpenCapRootCount (accepts j i) j (d i) (L j) Γ =
        (F (quotientBall C Γ r) : ℝ≥0∞) := by
    let R := W0.typeData 0 (j + 3) (capTypeStable j)
    obtain ⟨D₀,_,hBound₀⟩ := window_retained_bound R (oneWaistFace (j + 2)) (σ j i)
      (hσReg j i).1 (j + 2) (d i) (L j) (i : ℝ) (hd i) (Nat.cast_nonneg i)
    let D := max (i : ℝ) D₀
    have hDi : (i : ℝ) ≤ D := le_max_left _ _
    have hD : 0 ≤ D := (Nat.cast_nonneg i).trans hDi
    have hBound : FrickeScreenRetainedBound (ref j) (oneWaistFace (j + 2)) (σ j i)
        (j + 2) (d i) (L j) (i : ℝ) D :=
      fun p hp x hx => (hBound₀ p hp x hx).trans (le_max_right _ _)
    let r : ℝ≥0 := ⟨D+L j + 2,by linarith [hL j]⟩
    obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators R
    obtain ⟨M,F,_,_,hBall⟩ := intrinsic_rooted_fricke_count_has_Borel_ball_observable
      (ref j) (oneWaistFace (j + 2)) (σ j i) C b hb (hσReg j i).2
      (j + 2) (d i) (L j) i D (Nat.cast_nonneg _) hD (hL j) hBound r rfl
    refine ⟨D,r,F,hDi,hBall,?_⟩
    intro Γ
    rw [hBall Γ]
    exact native_accepted_cap_root_count_eq_intrinsic_screen R (oneWaistFace (j + 2)) (σ j i) Γ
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
    refine le_antisymm hPhys (le_trans ?_ (sum_of_fixed_area_bad_caps_le_actual_interior_count Γ
      l h (root Γ)))
    exact ENNReal.tsum_le_tsum fun j => iSup_le fun i => by
      rw [hRead j i Γ]
      exact actual_intrinsic_fixed_screen_count_le_bad_caps Γ l h j (W0.typeData 0 (j + 3)
        (capTypeStable j))
        (oneWaistFace (j + 2)) (σ j i) (d i) i (2 * D j i+L j)
  have hN (j : ℕ) : Measurable (N j) :=
    measurable_nativeOpenCapRootCount _ (by simp only [Set.ofPred_true]; exact
      MeasurableSet.univ) j 0 (L j)
  refine ⟨(Measurable.tsum hN).aemeasurable.congr hEq.symm,?_⟩
  rw [lintegral_congr_ae hEq,lintegral_tsum (fun j => (hN j).aemeasurable)]
  congr 1
  funext j
  refine (window_actual_limit_native_cap_root_expectation_eq_area_times_intensity A hc W0 S j
    (capTypeStable j)
    C η lam hlam hAnnealed hGeo gs ns hs hpos hg hdens (L j) (hL j)).trans ?_
  exact congrArg (fun m : ℝ≥0∞ => ENNReal.ofReal (localFiniteCapArea j) * m)
    (original_one_waist_lintegral_eq_scalar (L j) (fun L => ENNReal.ofReal (localCapWaistDensity
      P G lam j L)))

end WP.V5.Local.ConformalWitness.AnchoredHull

end

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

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
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Local.AreaRootedClasses
open WP.V5.Local.QuotientMassTransport

open WP.V5.Local.HyperbolicLaw WP.V5.Stage1.NativeQuotient
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology MatrixGroups

/-- A single actual WP limit has the waist intensity, the exact multiplicity
identity, and a simultaneous finite anchor for all positive-area sets. -/
theorem joint_window_cap_law (lam : ℝ) (hlam : 0 < lam) :
    let C := quotientClassicalGeometry
    let lifts := fun Γ : SurfaceGroup => CoherentLift.classicalLift Γ.val.group Γ.property.2
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt B₀ C lam (unframedQuotientLaw C η) ∧
      QuenchedAt B₀ C lam (unframedQuotientLaw C η) ∧
      (∀ j : ℕ, nativeCapWaistIntensity η j =
        (volume.restrict (Ioi 0)).withDensity
          (fun L => ENNReal.ofReal (localCapWaistDensity jointTheory (G₀) lam j L))) ∧
      (∀ h : ℝ, 0 ≤ h →
        let count (Γ : SurfaceGroup) :=
          capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h) (root Γ)
        AEMeasurable count η ∧
          (∫⁻ Γ, count Γ ∂η) =
            ∑' j : ℕ, ENNReal.ofReal (localFiniteCapArea j) *
              ∫⁻ L in Ioc 0 (h * localFiniteCapArea j),
                ENNReal.ofReal (localCapWaistDensity jointTheory (G₀) lam j L)) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ capSubcriticalExponent lam / (4 * Real.pi) →
        let f (j : ℕ) := localFiniteCapArea j *
          ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity jointTheory (G₀) lam j L
        let w (j : ℕ) := ((j : ℝ) + 2) ^ (1/2 : ℝ) *
          Real.exp (-(capSubcriticalExponent lam - 2 * Real.pi * h)*((j : ℝ) + 2))
        let count (Γ : SurfaceGroup) := capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h)
          (root Γ)
        let M := ∫⁻ Γ, count Γ ∂η
        AEMeasurable count η ∧ M ≤ ENNReal.ofReal (∑' j, f j) ∧
          M ≤ ENNReal.ofReal (K*h ^ 2*(∑' j, w j)) ∧ M < ⊤ ∧
          ∀ᵐ Γ ∂η, ∀ Y : Set (OrbitSurface Γ), area Γ Y ≠ 0 →
            let F := {E ∈ nativePSLBadGeodesicCaps Γ (lifts Γ) h | Y ⊆ E}
            F.Finite ∧ sSup (area Γ '' F) < ⊤ := by
  let C := quotientClassicalGeometry
  let lifts := fun Γ : SurfaceGroup => CoherentLift.classicalLift Γ.val.group Γ.property.2
  let S := (markedBoundarySource J₀).slices
  obtain ⟨_, _, η, hη⟩ :=
    JointPrintedFamily.exists_same_actual_joint_full_printed_factorial_family
      A₀ T₀ AC₀ B₀ W₀ μ₀ S C
  let p : {l : ℝ // 0 < l} := ⟨lam, hlam⟩
  obtain ⟨hProb, _, hIRS, _, hAnnealed, _, hQuenched, hGeo, _, _⟩ := hη p
  let _ := hProb
  obtain ⟨gs, ns, hs, hpos, hg, hd⟩ :=
    exists_positive_wp_density_sequence jointTheory (G₀) lam hlam.le
  refine ⟨η p, hProb, hIRS, hAnnealed, hQuenched, ?_, ?_, ?_⟩
  · intro j
    have hc : WP.Stable 0 (j + 3) := by unfold WP.Stable; omega
    exact window_actual_x2_native_cap_intensity_eq_density A₀ (AC₀).complete_domain W₀ S j hc
      C (η p) lam hlam hAnnealed (hGeo.mono (fun _ q => ⟨q.2, q.1⟩))
      gs ns hs hpos hg hd
  · intro h hh
    exact window_bad_cap_moment_eq_intensity_sum W₀ S C (η p) lifts gs ns hs hpos hg
      lam hlam hd hAnnealed (hGeo.mono (fun _ q => ⟨q.2, q.1⟩)) h hh
  · exact window_bad_cap_moment_and_anchor T₀ μ₀ W₀ S C (η p) hIRS lifts gs ns hs hpos hg
      lam hlam hd hAnnealed (hGeo.mono (fun _ q => ⟨q.2, q.1⟩))

end WP.V5.Local.ConformalWitness.AnchoredHull
