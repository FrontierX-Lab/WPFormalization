import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedJNorm.Finite
import Papers.WP.Proof.Spectral.Supercritical.ComplexCutContraction.Source
import Papers.WP.Proof.Spectral.Supercritical.OriginalCutPaths.Native
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWeakWeightedTrace
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Native
import Papers.WP.Proof.Spectral.Supercritical.RetainedMeanEnergy.Native

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualRetainedJNorm
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving WP.RandomGeometry
open WP.V5.Stage1.PruningCutTreeBasic WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.OriginalCutPaths
open WP.V5.Stage1.ComplexCutContraction WP.V5.DenseSpectral.ActualDualEnergy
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
local instance retainedJWeakDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance retainedJWeakFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The squared-bracket lower bound (M.4) on the original weak form domain.
The path-depth bound and the bound on untrimmed root-branch areas are
independent. The same native trimmed masses define the contraction and
the retained star. -/
theorem actual_original_weak_retained_J_mass_lower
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
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ c, originalNeumannVarianceGap (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) (pieceDomain_interior_nonempty l.group F (p c) (hp c)) γ)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hsmallΛ : 52 * Λ ≤ γ)
    (hbracket : 0 ≤ Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) -
      Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ))
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤)
    (hRayleigh : (weakEnergy l.group f).toReal ≤ Λ * ‖hf.toLp f‖ ^ 2) :
    let J := ambientOrderedRetainedMeanMap A T AC o X κ l p hp b τ side root
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b τ
    let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
    (Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) -
      Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ)) ^ 2 * ‖hf.toLp f‖ ^ 2 ≤
      WP.V5.Spectral.SupercriticalStar.starMass m₀ m (fun j => (J (hf.toLp f) j).re) +
      WP.V5.Spectral.SupercriticalStar.starMass m₀ m (fun j => (J (hf.toLp f) j).im) := by
  classical
  have hF : ∀ c ∈ F, Classes.length l.group c < b := by
    intro c hmem
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hb i
  have hroot : ∀ i, root ∉ side i := fun i =>
    PlanarCut.root_not_mem_planar_side (T.cut o) (T.cut_connected o)
      (fun j => ⟨side j, hside j⟩) root hrootpos i (side i) (hside i) (hgen i)
  let retained := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
  let V := Finset.univ \ retained.image (PlanarCut.childEnd (T.cut o) side)
  let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
  let m := fun v : Fin (T.cut o).components =>
    (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
      ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
  let r := fun i => physicalTrimmingRadius (H.length (κ i)) b
  let kap := fun i => conductance (H.length (κ i)) (r i)
  let E := (weakEnergy l.group f).toReal
  let T₀ := 10 * areaBound / (b * γ)
  let D := 2 * K / τ + 4 * K * T₀
  let α := (1 - 52 * Λ / γ) / (1 + 4 * b)
  obtain ⟨e, gx, gy, qL, qR, _, hmass, htrace, hcollar⟩ :=
    original_q8_on_weak A T AC Cuts o X κ hκ l p hp hY b hb₀ hb hsmall hG γ hγ hγ₁ hgap f hf hE
  let u := fun s : Fin k × Fin 2 =>
    ∫ t, (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
      then qL s.1 t else qR s.1 t) ∂circleMeasure
  let err := fun s => ‖u s - a ((T.cut o).edgeVertex s)‖ ^ 2
  have hsideMass (i : Fin k) : nativeSideMass A T AC o X κ l p (side i)
      (actualTrimmedAmbient l.group F b) = ∑ v ∈ side i, m v :=
    native_side_mass_eq_sum_real A T AC o X κ l p hp b (side i)
  have hweighted : (∑ i : Fin k, (∑ v ∈ side i, m v) * (err (i, 0) + err (i, 1))) ≤ T₀ * E := by
    calc
      _ = ∑ i : Fin k, nativeSideMass A T AC o X κ l p (side i)
          (actualTrimmedAmbient l.group F b) * (err (i, 0) + err (i, 1)) :=
        Finset.sum_congr rfl (fun i _ => congrArg (· * (err (i, 0) + err (i, 1))) (hsideMass i).symm)
      _ ≤ areaBound * ((10 / (b * γ)) * E) :=
        original_weighted_cut_error_of_root_area A T AC Cuts o X κ hκ l p hp hY side hside hgen
          root hroot areaBound ha₀ ha b err (fun _ => sq_nonneg _) _ htrace
      _ = T₀ * E := by dsimp [T₀]; ring
  have hretained : retained =
      Finset.univ.filter (fun i : Fin k => 0 < (∑ v ∈ side i, m v) ∧
        kap i / (∑ v ∈ side i, m v) ≤ τ) := by
    unfold retained retainedSourceEdges
    apply Finset.filter_congr
    intro i _
    rw [hsideMass i]
  have hkap (i : Fin k) : 0 ≤ kap i :=
    (div_pos (H.length_pos _) (fullResistance_pos _
      (physicalTrimmingRadius_pos _ b (H.length_pos _) (hb i)))).le
  have hcontract : (∑ v ∈ V, m v * ‖a v - a root‖ ^ 2) ≤ D * E := by
    dsimp only [V, D]
    rw [hretained]
    have hi : ∀ i ∈ Finset.univ.filter (fun i : Fin k => 0 < (∑ v ∈ side i, m v) ∧
        kap i / (∑ v ∈ side i, m v) ≤ τ), side i = {PlanarCut.childEnd (T.cut o) side i} := by
      rw [← hretained]
      exact hiso
    exact original_cut_contracted_mean_energy_complex_of_depth (T.cut o) (T.cut_connected o)
      side hside root hroot m a (fun _ => ENNReal.toReal_nonneg) kap (fun i => u (i, 0))
      (fun i => u (i, 1)) hkap K τ T₀ E hK hτ hdepth hi hcollar hweighted
  have hD : 0 ≤ D := by dsimp only [D, T₀]; positivity
  have hden : 0 < 1 + 4 * b := by positivity
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ((div_le_one hγ).mpr hsmallΛ)) hden.le
  have hfull : α * ‖hf.toLp f‖ ^ 2 ≤ ∑ v, m v * ‖a v‖ ^ 2 := by
    have he := mul_le_mul_of_nonneg_left hRayleigh (by positivity : 0 ≤ 52 / γ)
    simp only [nativeMaskedMeasure_mass] at hmass
    change ‖hf.toLp f‖ ^ 2 ≤ (1 + 4 * b) * (∑ v, m v * ‖a v‖ ^ 2) + (52 / γ) * E at hmass
    change (52 / γ) * E ≤ (52 / γ) * (Λ * ‖hf.toLp f‖ ^ 2) at he
    have hnum : (1 - 52 * Λ / γ) * ‖hf.toLp f‖ ^ 2 ≤
        (1 + 4 * b) * (∑ v, m v * ‖a v‖ ^ 2) := by
      simp only [div_eq_mul_inv] at hmass he ⊢
      nlinarith only [hmass, he]
    have hdiv : ((1 - 52 * Λ / γ) * ‖hf.toLp f‖ ^ 2) / (1 + 4 * b) ≤
        ∑ v, m v * ‖a v‖ ^ 2 :=
      (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hnum)
    simpa only [α, div_mul_eq_mul_div] using hdiv
  have hdist : (∑ v, m v * ‖a v - collapseLinearMap root V a v‖ ^ 2) ≤
      (D * Λ) * ‖hf.toLp f‖ ^ 2 := by
    rw [collapse_weighted_distance]
    exact hcontract.trans ((mul_le_mul_of_nonneg_left hRayleigh hD).trans_eq (by ring))
  dsimp only
  rw [original_ambient_retained_mass_eq_collapsed A T AC o X κ hκ l
    (Cuts.cut o X κ hκ) p hp hY side hside b τ hF hiso root (hf.toLp f)]
  exact finite_retained_mass_lower m (fun _ => ENNReal.toReal_nonneg) a (collapseLinearMap root V a)
    ‖hf.toLp f‖ α (D * Λ) (norm_nonneg _) hα (mul_nonneg hD hΛ) hfull hdist hbracket

/-- The retained-star energy in the proof of (M.3) on the original weak
form domain. The weighted endpoint errors are those of the same physical
collars that give the full-collar conductance energy bound. -/
theorem actual_original_weak_retained_J_energy
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0 < (T.cut o).genus root)
    (areaBound : ℝ) (ha₀ : 0 ≤ areaBound)
    (ha : ∀ i, ((T.cut o).edgeVertex (i, 0) = root ∨ (T.cut o).edgeVertex (i, 1) = root) →
      nativeSideMass A T AC o X κ l p (side i) univ ≤ areaBound)
    (τ b : ℝ) (hτ : 0 < τ) (hb₀ : 0 < b) (hb : ∀ i, H.length (κ i) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, PlanarCut.parentEnd (T.cut o) side i = root)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ c, originalNeumannVarianceGap (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) (pieceDomain_interior_nonempty l.group F (p c) (hp c)) γ)
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤) :
    let J := ambientOrderedRetainedMeanMap A T AC o X κ l p hp b τ side root
    let kap := nativeRetainedConductance A T AC o X κ l p side b τ
    WP.V5.Spectral.SupercriticalStar.starEnergy kap (fun j => (J (hf.toLp f) j).re) +
      WP.V5.Spectral.SupercriticalStar.starEnergy kap (fun j => (J (hf.toLp f) j).im) ≤
      (1 + Real.sqrt (2 * τ * (10 * areaBound / (b * γ)))) ^ 2 * (weakEnergy l.group f).toReal := by
  classical
  dsimp only
  have hroot : ∀ i, root ∉ side i := fun i =>
    PlanarCut.root_not_mem_planar_side (T.cut o) (T.cut_connected o)
      (fun j => ⟨side j, hside j⟩) root hrootpos i (side i) (hside i) (hgen i)
  obtain ⟨e, gx, gy, qL, qR, _, _, htrace, hcollar⟩ :=
    original_q8_on_weak A T AC Cuts o X κ hκ l p hp hY b hb₀ hb hsmall hG γ hγ hγ₁ hgap f hf hE
  let r := fun i => physicalTrimmingRadius (H.length (κ i)) b
  let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
  let u := fun s : Fin k × Fin 2 =>
    ∫ t, (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
      then qL s.1 t else qR s.1 t) ∂circleMeasure
  let err := fun s => ‖u s - a ((T.cut o).edgeVertex s)‖ ^ 2
  let retained := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
  let W := fun i => nativeSideMass A T AC o X κ l p (side i) (actualTrimmedAmbient l.group F b)
  let kap := fun i => conductance (H.length (κ i)) (r i)
  let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
  let κstar := nativeRetainedConductance A T AC o X κ l p side b τ
  let E := (weakEnergy l.group f).toReal
  let T₀ := 10 * areaBound / (b * γ)
  let J := ambientOrderedRetainedMeanMap A T AC o X κ l p hp b τ side root
  let pp (i : Fin k) := if (T.cut o).edgeVertex (i, 0) ∈ side i then u (i, 1) else u (i, 0)
  let qq (i : Fin k) := if (T.cut o).edgeVertex (i, 0) ∈ side i then u (i, 0) else u (i, 1)
  have hkap (i : Fin k) : 0 ≤ kap i :=
    (div_pos (H.length_pos _) (fullResistance_pos _
      (physicalTrimmingRadius_pos _ b (H.length_pos _) (hb i)))).le
  have hweighted : (∑ i : Fin k, W i * (err (i, 0) + err (i, 1))) ≤ T₀ * E := by
    calc
      _ ≤ areaBound * ((10 / (b * γ)) * E) :=
        original_weighted_cut_error_of_root_area A T AC Cuts o X κ hκ l p hp hY side hside hgen
          root hroot areaBound ha₀ ha b err (fun _ => sq_nonneg _) _ htrace
      _ = T₀ * E := by dsimp [T₀]; ring
  have hdiff (i : Fin k) : ‖pp i - qq i‖ ^ 2 = ‖u (i, 0) - u (i, 1)‖ ^ 2 := by
    by_cases h : (T.cut o).edgeVertex (i, 0) ∈ side i <;>
      simp only [pp, qq, h, ite_true, ite_false, norm_sub_rev]
  have herr (i : Fin k) (hi : i ∈ retained) :
      ‖pp i - a root‖ ^ 2 + ‖qq i - a (PlanarCut.childEnd (T.cut o) side i)‖ ^ 2 =
      err (i, 0) + err (i, 1) := by
    rw [← hparent i hi]
    by_cases h : (T.cut o).edgeVertex (i, 0) ∈ side i
    · simp only [pp, qq, err, PlanarCut.parentEnd, PlanarCut.childEnd, h, ite_true]
      exact add_comm _ _
    · simp only [pp, qq, err, PlanarCut.parentEnd, PlanarCut.childEnd, h, ite_false]
  have hr (j : Fin retained.card) : κstar j ≤ τ * m j := by
    have hh := (Finset.mem_filter.mp (selectedEdge_mem retained j)).2
    change 0 < m j ∧ κstar j / m j ≤ τ at hh
    exact (div_le_iff₀ hh.1).mp hh.2
  have hCollarRetained : (∑ j : Fin retained.card, κstar j *
      ‖pp (selectedEdge retained j) - qq (selectedEdge retained j)‖ ^ 2) ≤ E := by
    change (∑ j : Fin retained.card, kap (selectedEdge retained j) *
      ‖pp (selectedEdge retained j) - qq (selectedEdge retained j)‖ ^ 2) ≤ E
    rw [selectedEdge_sum retained (fun i => kap i * ‖pp i - qq i‖ ^ 2)]
    calc
      _ ≤ ∑ i : Fin k, kap i * ‖pp i - qq i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
          mul_nonneg (hkap i) (sq_nonneg _))
      _ ≤ E := by simp only [hdiff]; exact hcollar
  have ht : (∑ j : Fin retained.card, m j * (‖pp (selectedEdge retained j) - J (hf.toLp f) none‖ ^ 2 +
      ‖qq (selectedEdge retained j) - J (hf.toLp f) (some j)‖ ^ 2)) ≤ T₀ * E := by
    change (∑ j : Fin retained.card, W (selectedEdge retained j) *
      (‖pp (selectedEdge retained j) - a root‖ ^ 2 +
        ‖qq (selectedEdge retained j) - a (PlanarCut.childEnd (T.cut o) side (selectedEdge retained j))‖ ^ 2)) ≤ _
    rw [selectedEdge_sum retained (fun i => W i *
      (‖pp i - a root‖ ^ 2 + ‖qq i - a (PlanarCut.childEnd (T.cut o) side i)‖ ^ 2))]
    calc
      _ = ∑ i ∈ retained, W i * (err (i, 0) + err (i, 1)) :=
        Finset.sum_congr rfl (fun i hi => congrArg (W i * ·) (herr i hi))
      _ ≤ ∑ i : Fin k, W i * (err (i, 0) + err (i, 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ ≤ _ := hweighted
  rw [RetainedMeanEnergy.complex_star_energy]
  exact RetainedMeanEnergy.retained_mean_energy_bound κstar m
    (fun j => hkap (selectedEdge retained j)) τ T₀ E hτ.le (by dsimp [T₀]; positivity)
    ENNReal.toReal_nonneg hr (J (hf.toLp f) none) (fun j => J (hf.toLp f) (some j))
    (fun j => pp (selectedEdge retained j)) (fun j => qq (selectedEdge retained j)) hCollarRetained ht

end WP.V5.Stage1.ActualRetainedJNorm
