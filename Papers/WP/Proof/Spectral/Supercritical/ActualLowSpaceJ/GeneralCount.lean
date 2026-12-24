import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.Positive
import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexStarLowCount
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedJNorm.Weak

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.ActualRetainedJNorm
open WP.V5.Spectral.RawLowSpace
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance generalRawCountDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance generalRawCountFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- Upper count in (M.3) for a deterministic original cut. The root-leaf
condition and the independent depth and physical area bounds are exactly
the hypotheses used by the weak form comparison. -/
theorem actual_low_count_le_retained_star_of_depth_and_area
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0 < (T.cut o).genus root)
    (K : ℝ) (hK : 0 ≤ K)
    (hdepth : ∀ v (w : (PlanarCut.graph (T.cut o)).Walk root v), w.IsPath → (w.length : ℝ) ≤ K)
    (areaBound : ℝ) (ha₀ : 0 ≤ areaBound)
    (ha : ∀ i, ((T.cut o).edgeVertex (i, 0) = root ∨ (T.cut o).edgeVertex (i, 1) = root) →
      nativeSideMass A T AC o X κ l p (side i) univ ≤ areaBound)
    (τ b : ℝ) (hτ : 0 < τ) (hb₀ : 0 < b) (hb : ∀ i, H.length (κ i) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, side i = {PlanarCut.childEnd (T.cut o) side i})
    (hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, PlanarCut.parentEnd (T.cut o) side i = root)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hbracket : 0 < Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) -
      Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ)) :
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b τ
    let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
    let kap := nativeRetainedConductance A T AC o X κ l p side b τ
    let a := (Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) -
      Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ)) ^ 2
    let Bstar := (1 + Real.sqrt (2 * τ * (10 * areaBound / (b * γ)))) ^ 2
    ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤
      (WP.V5.Spectral.SupercriticalStar.starPositiveCount m₀ m kap (Bstar * Λ / a) : ℝ≥0∞) := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area (B).surface hc l)⟩
  let m₀ := nativeRetainedRootMass A T AC o X κ l p side b τ
  let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
  let kap := nativeRetainedConductance A T AC o X κ l p side b τ
  let a := (Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) -
    Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ)) ^ 2
  let B₀ := (1 + Real.sqrt (2 * τ * (10 * areaBound / (b * γ)))) ^ 2
  let J := rawRetainedJMap A T AC o X κ l p hp b τ side root hG Λ
  have hsmallΛ : 52 * Λ ≤ γ := by
    have hp : 0 < Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) :=
      lt_of_le_of_lt (Real.sqrt_nonneg _) (sub_pos.mp hbracket)
    have hn := (div_pos_iff_of_pos_right (by positivity : 0 < 1 + 4 * b)).mp (Real.sqrt_pos.mp hp)
    exact (div_le_one hγ).mp (sub_nonneg.mp hn.le)
  have haPos : 0 < a := sq_pos_of_pos hbracket
  have hB : 0 ≤ B₀ := sq_nonneg _
  have hcutoff : 0 ≤ B₀ * Λ / a := div_nonneg (mul_nonneg hB hΛ) haPos.le
  have hm₀ : 0 < m₀ := actual_retained_root_mass_pos A T AC Cuts o X κ hκ l p hp hY side hside hgen
    root hrootpos b τ hb₀.le hb hsmall hiso
  obtain ⟨hm, hkap⟩ := actual_selected_masses_conductances_pos A T AC o X κ l p side b τ hb
  have hmass (f : rawWindow l.group hG Λ) :
      a * ‖(rawToWindow l.group hG Λ f : ActualPDE.L2Space l.group)‖ ^ 2 ≤
      WP.V5.Spectral.ComplexStar.complexStarMass m₀ m (J f) := by
    let hf := (rawWindow_smooth l.group hG Λ f).2
    have hform := FermiCollar.ApprovedClassical.actual_form_dictionary l.group hG f.val hf
    have hE := raw_complete_energy_bound (A := A) (X := X) (l := l) hG Λ hΛ f
    have hfinite : FermiCollar.ClassicalTargets.weakEnergy l.group f.val < ⊤ := by
      rw [← hform]
      exact hE.1
    have hRayleigh : (FermiCollar.ClassicalTargets.weakEnergy l.group f.val).toReal ≤
        Λ * ‖hf.toLp f.val‖ ^ 2 := by
      rw [← hform]
      exact hE.2
    have h := actual_original_weak_retained_J_mass_lower A T AC Cuts o X κ hκ l
      p hp hY side hside hgen root hrootpos K hK hdepth areaBound ha₀ ha τ b hτ hb₀ hb hsmall
      hiso hG γ hγ hγ₁ hgap Λ hΛ hsmallΛ hbracket.le f.val hf
      hfinite hRayleigh
    change _ ≤ m₀ * ‖J f none‖ ^ 2 + ∑ j, m j * ‖J f (some j)‖ ^ 2
    rw [← complex_star_mass]
    exact h
  have henergy (f : rawWindow l.group hG Λ) :
      WP.V5.Spectral.ComplexStar.complexStarEnergy kap (J f) ≤
      B₀ * (energy l.group hG (rawToWindow l.group hG Λ f : ActualPDE.L2Space l.group)).toReal := by
    let hf := (rawWindow_smooth l.group hG Λ f).2
    have hform := FermiCollar.ApprovedClassical.actual_form_dictionary l.group hG f.val hf
    have hE := raw_complete_energy_bound (A := A) (X := X) (l := l) hG Λ hΛ f
    have hfinite : FermiCollar.ClassicalTargets.weakEnergy l.group f.val < ⊤ := by
      rw [← hform]
      exact hE.1
    have h := actual_original_weak_retained_J_energy A T AC Cuts o X κ hκ l p hp hY side hside hgen
      root hrootpos areaBound ha₀ ha τ b hτ hb₀ hb hsmall hparent hG γ hγ hγ₁ hgap f.val hf
      hfinite
    change (∑ j, kap j * ‖J f (some j) - J f none‖ ^ 2) ≤ _
    rw [← RetainedMeanEnergy.complex_star_energy]
    rw [← hform] at h
    exact h
  have hker (f : rawWindow l.group hG Λ) (hf : J f = 0) : f = 0 := by
    have h := hmass f
    rw [hf, WP.V5.Spectral.ComplexStar.complexStarMass] at h
    simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, Finset.sum_const_zero, add_zero] at h
    have hnorm : ‖(rawToWindow l.group hG Λ f : ActualPDE.L2Space l.group)‖ = 0 := by
      by_contra hn
      exact (not_lt_of_ge h) (mul_pos haPos (sq_pos_of_ne_zero hn))
    have hw : rawToWindow l.group hG Λ f = 0 := Subtype.ext (norm_eq_zero.mp hnorm)
    exact (rawToWindow_bijective l.group hG Λ).1
      (hw.trans (map_zero (rawToWindow l.group hG Λ)).symm)
  have hinj : Function.Injective J := by
    intro f g hfg
    apply sub_eq_zero.mp
    exact hker (f - g) (by rw [map_sub, hfg, sub_self])
  have hlow (v) (hv : v ∈ LinearMap.range J) :
      WP.V5.Spectral.ComplexStar.complexStarEnergy kap v ≤
        (B₀ * Λ / a) * WP.V5.Spectral.ComplexStar.complexStarMass m₀ m v := by
    obtain ⟨f, rfl⟩ := hv
    have hr:=(raw_complete_energy_bound (A:=A) (X:=X) (l:=l) (hG:=hG) (t:=Λ) (ht:=hΛ) (f:=f)).2
    calc
      _≤B₀*(WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (rawToWindow l.group hG Λ f : ActualPDE.L2Space l.group)).toReal:=henergy f
      _≤B₀*(Λ*‖(rawToWindow l.group hG Λ f : ActualPDE.L2Space l.group)‖^2):=
        mul_le_mul_of_nonneg_left hr hB
      _=(B₀*Λ/a)*(a*‖(rawToWindow l.group hG Λ f : ActualPDE.L2Space l.group)‖^2):=by
        field_simp [haPos.ne']
      _≤_:=mul_le_mul_of_nonneg_left (hmass f) hcutoff
  have hd:=WP.V5.Spectral.ComplexStar.complex_star_low_subspace_dimension m₀ m kap hm₀ hm
    (B₀*Λ/a) (LinearMap.range J) hlow
  rw [LinearMap.finrank_range_of_inj hinj] at hd
  have hnat : Module.finrank ℂ (rawWindow l.group hG Λ)-1≤
      WP.V5.Spectral.SupercriticalStar.starLowCount m₀ m kap (B₀*Λ/a) := by omega
  change ActualOperator.lowEnergyMeasure l.group hG {e|e.val≤Λ}≤
    (WP.V5.Spectral.SupercriticalStar.starPositiveCount m₀ m kap (B₀*Λ/a):ℝ≥0∞)
  rw [WP.V5.Spectral.SupercriticalStar.starPositiveCount_eq_low m₀ m kap hm₀ hm hkap,
    ←rawWindow_dimension_minus_one_eq_original_count l.group hG Λ]
  exact_mod_cast hnat

end WP.V5.Stage1.ActualLowSpaceJ
