import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedJNorm.Weak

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
local instance retainedJPaperMassDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance retainedJPaperMassFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Formula (M.4) with the common absolute constant 52 in its two
positions. Both the first square root and the bracket are strictly positive. -/
theorem actual_original_weak_retained_J_mass_lower_paper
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
    (Λ : ℝ)
    (hfirst : 0 < Real.sqrt ((1 - 52 * Λ / γ) / (1 + 52 * b)))
    (hbracket : 0 < Real.sqrt ((1 - 52 * Λ / γ) / (1 + 52 * b)) -
      Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ))
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤)
    (hRayleigh : (weakEnergy l.group f).toReal ≤ Λ * ‖hf.toLp f‖ ^ 2) :
    let J := ambientOrderedRetainedMeanMap A T AC o X κ l p hp b τ side root
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b τ
    let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
    (Real.sqrt ((1 - 52 * Λ / γ) / (1 + 52 * b)) -
      Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ)) ^ 2 * ‖hf.toLp f‖ ^ 2 ≤
      WP.V5.Spectral.SupercriticalStar.starMass m₀ m (fun j => (J (hf.toLp f) j).re) +
      WP.V5.Spectral.SupercriticalStar.starMass m₀ m (fun j => (J (hf.toLp f) j).im) := by
  have hden : 0 < 1 + 4 * b := by positivity
  have hdenPaper : 0 < 1 + 52 * b := by positivity
  have hnum : 0 < 1 - 52 * Λ / γ :=
    (div_pos_iff_of_pos_right hdenPaper).mp (Real.sqrt_pos.mp hfirst)
  have hsmallΛ : 52 * Λ ≤ γ := (div_le_one hγ).mp (sub_nonneg.mp hnum.le)
  have hroot : Real.sqrt ((1 - 52 * Λ / γ) / (1 + 52 * b)) ≤
      Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hnum.le hden (by linarith))
  let D := 2 * K / τ + 4 * K * (10 * areaBound / (b * γ))
  have hmono : Real.sqrt ((1 - 52 * Λ / γ) / (1 + 52 * b)) - Real.sqrt (D * Λ) ≤
      Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) - Real.sqrt (D * Λ) :=
    sub_le_sub_right hroot _
  have hpositive : 0 ≤ Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) - Real.sqrt (D * Λ) :=
    hbracket.le.trans hmono
  by_cases hΛ : 0 ≤ Λ
  · have hmass := actual_original_weak_retained_J_mass_lower A T AC Cuts o X κ hκ l p hp hY
      side hside hgen root hrootpos K hK hdepth areaBound ha₀ ha τ b hτ hb₀ hb hsmall
      hiso hG γ hγ hγ₁ hgap Λ hΛ hsmallΛ hpositive f hf hE hRayleigh
    dsimp only at hmass ⊢
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbracket.le hmono 2) (sq_nonneg _)).trans hmass
  · have hzero : hf.toLp f = 0 := by
      by_contra hne
      have hn : 0 < ‖hf.toLp f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      exact (not_lt_of_ge (ENNReal.toReal_nonneg.trans hRayleigh)) (mul_neg_of_neg_of_pos (lt_of_not_ge hΛ) hn)
    dsimp only
    rw [hzero, map_zero]
    simp only [WP.V5.Spectral.SupercriticalStar.starMass, Pi.zero_apply, Complex.zero_re, Complex.zero_im,
      norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero, le_refl]

end WP.V5.Stage1.ActualRetainedJNorm
