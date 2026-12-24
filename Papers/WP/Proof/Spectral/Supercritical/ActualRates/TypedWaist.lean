import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScoreComparison

/-! The collar rate (17.7) in the original bounded-density normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.SupercriticalActualRates

open Set MeasureTheory WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.RandomGeometry WP.V5.DenseGeometry WP.V5.EndpointCuts WP.V5.EndpointWaists
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningAttachment WP.V5.Stage1.PruningRetainedArea
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology BigOperators

universe u v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance ratesDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance ratesFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ ho)

private theorem distortion_upper (b δ : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hbsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    0 < 1 - 3 * b / Real.pi ∧
      (1 + 4 * δ / b) / (1 - 3 * b / Real.pi) ≤ 1 + 8 * (b + δ / b) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hbhalf : b ≤ 1 / 2 := by
    refine hbsmall.trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hbπ : 3 * b / Real.pi ≤ b := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr Real.pi_gt_three.le)]
  have hd : 0 < 1 - 3 * b / Real.pi := by linarith
  have hnon : 0 ≤ b + δ / b := add_nonneg hb.le (div_nonneg hδ hb.le)
  refine ⟨hd,(div_le_iff₀ hd).mpr ?_⟩
  have hm : (8 * (b + δ / b)) * (1 / 2 : ℝ) ≤
      (8 * (b + δ / b)) * (1 - 3 * b / Real.pi) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hterm : (4 * δ) / b = 4 * (δ / b) := by ring
  calc
    1 + 4 * δ / b ≤ (1 - 3 * b / Real.pi) + 8 * (b + δ / b) * (1 / 2 : ℝ) := by
      rw [hterm]
      linarith [hb.le]
    _ ≤ (1 - 3 * b / Real.pi) + 8 * (b + δ / b) * (1 - 3 * b / Real.pi) :=
      add_le_add le_rfl hm
    _ = _ := by ring

/-- On an original cut the actual conductance divided by its trimmed
branch mass satisfies (17.7), with one explicit absolute constant.
The cusp number is the original planar side type, and no spectral gap
or random isolation hypothesis enters the local estimate. -/
theorem actual_typed_waist_rate
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e)))
    (b δ : ℝ) (hb : 0 < b) (hδ : δ ≤ b / 4)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ e, H.length (κ e) ≤ δ) (e : Fin k) :
    let W := nativeSideMass A T AC o X κ l p (U e) (actualTrimmedAmbient l.group F b)
    let c := conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    let nominal := H.length (κ e) / (physicalP * ((planarPrimitiveCuspType H (κ e) : ℝ) - 1))
    0 < W ∧ 0 ≤ c / W / nominal - 1 ∧
      c / W / nominal - 1 ≤ 8 * (b + δ / b) := by
  dsimp only
  let W := nativeSideMass A T AC o X κ l p (U e) (actualTrimmedAmbient l.group F b)
  let ℓ := H.length (κ e)
  let c := conductance ℓ (physicalTrimmingRadius ℓ b)
  let q := ((T.cut o).cuspSet (U e)).card
  let a := 2 * Real.pi * ((q : ℝ) - 1)
  let d := 1 - 3 * b / Real.pi
  let x := ℓ / Real.pi / a
  have hℓ : 0 < ℓ := H.length_pos _
  have hδ0 : 0 ≤ δ := hℓ.le.trans (hlen e)
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast H.planar_stable (κ e) _ (hlabel e)
  have ha : 0 < a := mul_pos (by positivity) (by linarith)
  obtain ⟨hd,hK⟩ := distortion_upper b δ hb hδ0 hsmall
  have hd' : 0 < d := hd
  have hx : 0 < x := div_pos (div_pos hℓ Real.pi_pos) ha
  have hlo : d * a ≤ W := native_trimmed_planar_cap_mass_lower T A AC Cuts o X κ ho l p hp hY e (U e)
    (hside e) (hgen e) b δ hb.le hδ hsmall hlen
  have hhi : W ≤ a := nativeSideMass_le A T AC Cuts o X κ ho l p hp hY e (U e) (hside e) (hgen e) _
  have hW : 0 < W := (mul_pos hd' ha).trans_le hlo
  obtain ⟨hc0,hc1⟩ := actual_trimming_conductance_error ℓ δ b hℓ (hlen e) hδ
  have hnom : ℓ / (physicalP * ((planarPrimitiveCuspType H (κ e) : ℝ) - 1)) = x := by
    rw [planarPrimitiveCuspType_of_side H (κ e) _ (hlabel e)]
    simp only [x,a,q,physicalP]
    field_simp [Real.pi_ne_zero, show (q : ℝ) - 1 ≠ 0 by linarith]
  rw [hnom]
  refine ⟨hW,sub_nonneg.mpr ((le_div_iff₀ hx).mpr ?_),?_⟩
  · rw [one_mul]
    exact (div_le_div_of_nonneg_left (div_nonneg hℓ.le Real.pi_pos.le) hW hhi).trans
      (div_le_div_of_nonneg_right hc0 hW.le)
  · apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hx).mpr
    calc
      c / W ≤ (ℓ / Real.pi * (1 + 4 * δ / b)) / (d * a) :=
        (div_le_div_of_nonneg_left ((div_pos hℓ Real.pi_pos).le.trans hc0)
          (mul_pos hd' ha) hlo).trans
          (div_le_div_of_nonneg_right hc1 (mul_pos hd' ha).le)
      _ = ((1 + 4 * δ / b) / d) * x := by dsimp only [x]; ring
      _ ≤ (1 + 8 * (b + δ / b)) * x := mul_le_mul_of_nonneg_right hK hx.le
      _ = _ := by ring

end WP.V5.Stage1.SupercriticalActualRates
