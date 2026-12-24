import Papers.WP.Proof.Geometry.ActualSharpTrimming
import Papers.WP.Proof.Spectral.ActualStarConductance

/-! Conductance and spectral counts for the same retained star of Lemma M.2. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Stage1.ActualLowSpaceJ

open WP.V5.Stage1.FermiCollar
open Filter
open scoped _root_.Topology

/-- Uniform in the edge, the length cutoff and the scale. The coefficient is
absolute near zero and finite on every closed ratio interval below one. -/
theorem uniform_conductance_below_one :
    ∀ ρ : ℝ, ρ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ x δ b : ℝ, 0 < x → x ≤ δ → δ < b → δ / b ≤ ρ →
        conductance x (physicalTrimmingRadius x b) ≤
          (x / Real.pi) * (1 + C * (δ / b)) := by
  intro ρ hρ
  let A := Real.pi / fullResistance (physicalTrimmingRadius ρ 1)
  refine ⟨4 * max 1 A, by have := le_max_left (1:ℝ) A; linarith, ?_⟩
  intro x δ b hx hd hb hratio
  have hd0 := hx.trans_le hd
  have hb0 := hd0.trans hb
  have hr := div_pos hd0 hb0
  have hρ0 := hr.trans_le hratio
  have hp := div_pos hx Real.pi_pos
  by_cases hs : δ ≤ b / 4
  · have hu := (actual_trimming_conductance_error x δ b hx hd hs).2
    refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hp.le)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (by have := le_max_left (1:ℝ) A; linarith) hr.le
  · have hr' : 1 / 4 ≤ δ / b := (le_div_iff₀ hb0).mpr (by linarith)
    have hδρ : δ ≤ ρ * b := (div_le_iff₀ hb0).mp hratio
    have hu := (sharp_conductance_envelope hx (hd.trans hδρ)
      (show ρ * b < b by simpa using mul_lt_mul_of_pos_right hρ hb0)).2.1
    have he : physicalTrimmingRadius (ρ * b) b = physicalTrimmingRadius ρ 1 := by
      unfold physicalTrimmingRadius
      congr 1
      field_simp
    rw [he] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    have hm : 0 ≤ max 1 A := le_trans zero_le_one (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left hr' hm
    change A ≤ 1 + 4 * max 1 A * (δ / b)
    linarith [le_max_right (1:ℝ) A]


open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal _root_.Topology
open Filter

universe u v w z
open WP.V5.Stage1.ActualRetainedJNorm WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.SupercriticalStar
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition
open WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
attribute [local instance] comparisonWithChambersDiscrete comparisonWithChambersFree
local notation "F₀" => physicalCut A X κ
local notation "F" =>
  cutClasses (BorderedGeometry.surface (A.model g n X)) hc
    (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

set_option maxHeartbeats 3800000 in
-- The lift, chamber areas, trimmed masses and spectrum depend on the same source cut.
/-- The original comparison with the physical chamber representatives supplied
by the cut itself. The edge error uses the full family of admissible triples. -/
theorem actual_uniform_retained_star :
    ∃ p : Fin (T.cut o).components → ℍ, ∃ hp : ∀ c, p c ∈ cutOpen l.group F,
      (∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model) ∧
      (∀ c, ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
        (pieceDomain l.group F (p c)) univ = (R c).model.surface.area univ) ∧
      ∀ (side : Fin k → Finset (Fin (T.cut o).components))
    (_hside : ∀ i, (T.cut o).IsSide i (side i)) (_hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (_hrootpos : 0 < (T.cut o).genus root)
    (K : ℝ) (_hK : 0 ≤ K)
    (_hdepth : ∀ v (w : (PlanarCut.graph (T.cut o)).Walk root v), w.IsPath → (w.length : ℝ) ≤ K)
    (areaConstant : ℝ) (_hAreaConstant : 0 ≤ areaConstant)
    (_ha : ∀ i, ((T.cut o).edgeVertex (i, 0) = root ∨ (T.cut o).edgeVertex (i, 1) = root) →
      (∑ v ∈ side i, (R v).model.surface.area univ).toReal ≤ areaConstant * K)
    (τ δ b : ℝ) (_hτ : 0 < τ) (_hb₀ : 0 < b) (_hδ : δ < b)
    (_hlen : ∀ i, H.length (κ i) ≤ δ)
    (_hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (_hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, side i = {PlanarCut.childEnd (T.cut o) side i})
    (_hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, PlanarCut.parentEnd (T.cut o) side i = root)
    (γ : ℝ) (_hγ : 0 < γ) (_hγ₁ : γ ≤ 1)
    (_hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ),
    let hG := ActualOperator.closedDifferentialGraph_singleValued l.group
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b τ
    let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
    let kap := nativeRetainedConductance A T AC o X κ l p side b τ
    let mass := fun v : Fin (T.cut o).components =>
      (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
        ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
    let area := fun v : Fin (T.cut o).components => ((R v).model.surface.area univ).toReal
    let κedge := fun i : Fin k => conductance (H.length (κ i))
      (physicalTrimmingRadius (H.length (κ i)) b)
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ T₀ ≤ 10 * areaConstant * K / (b * γ) ∧
      (∀ Λ : ℝ, Λ < 1 / 4 →
        let α := Real.sqrt ((1 - 52 * Λ / γ) / (1 + 52 * b))
        let bracket := α - Real.sqrt ((2 * K / τ + 4 * K * T₀) * Λ)
        0 < α → 0 < bracket →
        let N := ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ}
        let Bstar := (1 + Real.sqrt (2 * τ * T₀)) ^ 2
        (starPositiveCount m₀ m kap Λ : ℝ≥0∞) ≤ N ∧
          N ≤ (starPositiveCount m₀ m kap (Bstar * Λ / bracket ^ 2) : ℝ≥0∞)) ∧
      (∀ v, (1 - 3 * b / Real.pi) * area v ≤ mass v ∧ mass v ≤ area v) ∧
    (let E := {x : ℝ × ℝ × ℝ // 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2}
     let r (x : E) := x.val.2.1 / x.val.2.2
     let err (x : E) := conductance x.val.1 (physicalTrimmingRadius x.val.1 x.val.2.2) /
       (x.val.1 / Real.pi) - 1
     Asymptotics.IsBigO (Filter.comap r (𝓝 0)) err r ∧
       ∀ i, ∃ e : E, e.val = (H.length (κ i), δ, b) ∧
         κedge i = (H.length (κ i) / Real.pi) * (1 + err e) ∧
         H.length (κ i) / Real.pi ≤ κedge i ∧
         κedge i ≤ (H.length (κ i) / Real.pi) *
           (Real.pi / fullResistance (physicalTrimmingRadius δ b))) := by
  obtain ⟨p,hp,hY,hArea,hs⟩ := joint_retained_star A T AC Cuts o X κ hκ l
  refine ⟨p,hp,hY,hArea,?_⟩
  intro side hside hgen root hroot K hK hdepth c hc0 ha τ δ b hτ hb hδ hlen hsmall
    hiso hparent γ hγ hγ₁ hgap
  obtain ⟨t,ht,ht',hc',hm,_⟩ := hs side hside hgen root hroot K hK hdepth c hc0 ha
    τ δ b hτ hb hδ hlen hsmall hiso hparent γ hγ hγ₁ hgap
  refine ⟨t,ht,ht',hc',hm,joint_conductance_uniform.2,?_⟩
  intro i
  have hi := H.length_pos (κ i)
  have he := sharp_conductance_envelope hi (hlen i) hδ
  refine ⟨⟨(H.length (κ i), δ, b),hi,hlen i,hδ⟩,rfl,?_,he.1,he.2.1⟩
  exact (joint_conductance_uniform.1 ⟨(H.length (κ i), δ, b),hi,hlen i,hδ⟩).1

end WP.V5.Stage1.ActualLowSpaceJ
