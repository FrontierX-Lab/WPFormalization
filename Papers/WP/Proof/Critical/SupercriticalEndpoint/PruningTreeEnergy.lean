import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmingConductance
import Papers.WP.Proof.Spectral.Supercritical.ComplexCutContraction.Mass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCutTreeBasic

/-! The whole-tree energy estimate (Q.12) on the original cut incidence. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.V5.Stage1.PruningTreeEnergy

open WP.External WP.V5.Stage1.FermiCollar WP.V5.Stage1.ComplexCutContraction

/-- Physical conductances on the entire cut, with both endpoint errors from
the same observation. The full-tree estimate is independent of the pruning
threshold and allows a diverging coefficient `δ / (b * γ)`. -/
theorem physical_cut_tree_energy_le {n r : ℕ} (D : MulticurveCutData n r)
    (a : Fin D.components → ℂ) (p : Fin r × Fin 2 → ℂ) (ell : Fin r → ℝ)
    (δ b γ E : ℝ) (hδ : 0 ≤ δ) (hb : 0 < b) (_hγ : 0 < γ) (hE : 0 ≤ E)
    (htrim : δ ≤ b / 4) (hell : ∀ e, 0 < ell e) (hlen : ∀ e, ell e ≤ δ)
    (hcollar : (∑ e, conductance (ell e) (physicalTrimmingRadius (ell e) b) *
      ‖p (e, 0) - p (e, 1)‖ ^ 2) ≤ E)
    (htrace : (∑ s, ‖p s - a (D.edgeVertex s)‖ ^ 2) ≤ 10 / (b * γ) * E) :
    (∑ e, conductance (ell e) (physicalTrimmingRadius (ell e) b) *
      ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2) ≤
      40 * (1 + δ / (b * γ)) * E := by
  let κ := fun e => conductance (ell e) (physicalTrimmingRadius (ell e) b)
  let t := fun e => ‖p (e, 0) - a (D.edgeVertex (e, 0))‖ ^ 2 +
    ‖p (e, 1) - a (D.edgeVertex (e, 1))‖ ^ 2
  have hκ (e : Fin r) : 0 ≤ κ e :=
    (div_pos (hell e) (fullResistance_pos _ (physicalTrimmingRadius_pos _ b
      (hell e) (by linarith only [hb, htrim, hlen e])))).le
  have hratio : 4 * δ / b ≤ 1 := (div_le_iff₀ hb).mpr (by linarith)
  have hκupper (e : Fin r) : κ e ≤ δ := by
    calc
      κ e ≤ (ell e / Real.pi) * (1 + 4 * δ / b) :=
        (actual_trimming_conductance_error _ _ _ (hell e) (hlen e) htrim).2
      _ ≤ (ell e / Real.pi) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hell e).le Real.pi_pos.le)
      _ ≤ ell e := by
        rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (hell e).le
      _ ≤ δ := hlen e
  have htrace' : ∑ e, t e ≤ 10 / (b * γ) * E := by
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, t] using htrace
  calc
    _ ≤ ∑ e, (2 * (κ e * ‖p (e, 0) - p (e, 1)‖ ^ 2) + 4 * (δ * t e)) := by
      apply Finset.sum_le_sum
      intro e _
      have he := mul_le_mul_of_nonneg_left
        (cut_endpoint_jump_sq_complex D a (fun f => p (f, 0)) (fun f => p (f, 1)) e)
        (hκ e)
      have ht := mul_le_mul_of_nonneg_right (hκupper e) (show 0 ≤ t e by positivity)
      linarith [he, ht]
    _ = 2 * (∑ e, κ e * ‖p (e, 0) - p (e, 1)‖ ^ 2) + 4 * (δ * ∑ e, t e) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * E + 4 * (δ * (10 / (b * γ) * E)) :=
      add_le_add (mul_le_mul_of_nonneg_left hcollar (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrace' hδ) (by norm_num))
    _ ≤ _ := by ring_nf; linarith

end WP.V5.Stage1.PruningTreeEnergy

namespace WP.V5.Stage1.PruningCutTreeBasic

open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.PruningTreeEnergy
open scoped UpperHalfPlane MatrixGroups

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance treeEnergyDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance treeEnergyFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀
  (physicalCut_simple A T AC o X κ hκ) (physicalCut_disjoint A T AC o X κ hκ)
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

/-- Q.12 for the exact same physical means as Q.8 and Q.9. -/
theorem original_tree_energy_le_from_basic
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (e : ∀ c, SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b δ γ : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) (_hγ : 0 < γ)
    (htrim : δ ≤ b / 4) (hlen : ∀ i, H.length (κ i) ≤ δ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (f : OrbitSurface l.group → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable l.group f)
    (hbasic : OriginalCutTreeBasicBounds A T AC Cuts o X κ hκ l p hp e b γ hG f hf) :
    let E := (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hf.2.toLp f)).toReal
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.2.toLp f)
    (∑ i, conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b) *
      ‖a ((T.cut o).edgeVertex (i, 1)) - a ((T.cut o).edgeVertex (i, 0))‖ ^ 2) ≤
      40 * (1 + δ / (b * γ)) * E := by
  exact physical_cut_tree_energy_le (T.cut o) _ _ (H.length ∘ κ)
    δ b γ _ hδ hb _hγ ENNReal.toReal_nonneg htrim (fun i => H.length_pos (κ i)) hlen
    hbasic.2.2 hbasic.2.1

end WP.V5.Stage1.PruningCutTreeBasic
