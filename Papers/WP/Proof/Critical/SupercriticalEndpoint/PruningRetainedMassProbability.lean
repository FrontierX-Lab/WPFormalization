import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedRootMass

/-! The retained leaf/root mass ratio at the original logarithmic cutoffs. -/

noncomputable section

set_option autoImplicit false

open scoped ENNReal Topology UpperHalfPlane

universe u v w z

namespace WP.V5.Stage1.PruningRetainedGoodEvent

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseScales WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.PruningRetainedArea WP.V5.Stage1.NativeRetainedStar

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The short eligible area divided by the deterministic central mass lower
bound is bounded in WP probability at the original `R²/g` scale. -/
theorem dense_retained_area_ratio_probability_bound (MI : MirzakhaniIntegration G H T) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ → ℕ), DenseGrowth n → ∀ M : ℝ, 0 < M →
      ∀ᶠ g : ℕ in atTop,
        let L := Real.log ((n g : ℝ) + 2)
        let R := L ^ 2
        let τ := R / denseS P g (n g)
        (wpProbability G g (n g)).real
          {X | (Real.pi * (n g : ℝ) / 2) * (M * R ^ 2 / (g : ℝ)) ≤
            shortEligibleCapArea H X τ L⁻¹} ≤ D / M := by
  obtain ⟨D, hD, hmean⟩ := dense_short_eligible_cap_area_mean_le H T MI
  refine ⟨2 * D / Real.pi, by positivity, ?_⟩
  intro n hn M hM
  have hε := (actual_epsilon_cusp_genus_ratio n hn).eventually
    (eventually_gt_nhds (show (1 : ℝ) < 5 / 2 by norm_num))
  filter_upwards [hmean n hn, hε, eventually_ge_atTop (2 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hm he hg hng
  let L := Real.log ((n g : ℝ) + 2)
  let R := L ^ 2
  let τ := R / denseS P g (n g)
  let θ := (Real.pi * (n g : ℝ) / 2) * (M * R ^ 2 / (g : ℝ))
  have hnPos : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hgPos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hL : 0 < L :=
    Real.log_pos (by nlinarith only [Nat.cast_nonneg (α := ℝ) (n g)])
  have hR : 0 < R := by dsimp only [R]; positivity
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hePos := (dense_parameters_positive P g (n g) (by omega) hng).2.1
  have hgenus : (g : ℝ) ≤ denseEpsilon g (n g) * (n g : ℝ) := by
    simpa only [one_mul] using ((lt_div_iff₀ hgPos).mp he).le
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := wpProbability G g (n g))
    (f := fun X => shortEligibleCapArea H X τ L⁻¹)
    (ae_of_all _ (fun X => shortEligibleCapArea_nonneg H X _ _))
    (shortEligibleCapArea_integrable H T MI hg τ L⁻¹) θ
  change (wpProbability G g (n g)).real {X | θ ≤ shortEligibleCapArea H X τ L⁻¹} ≤
    2 * D / Real.pi / M
  apply (mul_le_mul_iff_left₀ hθ).mp
  calc
    _ ≤ D * R ^ 2 / denseEpsilon g (n g) := by
      simpa only [mul_comm] using hMarkov.trans hm
    _ = (D * R ^ 2 * (n g : ℝ)) / (denseEpsilon g (n g) * (n g : ℝ)) := by
      field_simp [hePos.ne', hnPos.ne'] <;> ring
    _ ≤ (D * R ^ 2 * (n g : ℝ)) / (g : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hgPos hgenus
    _ = (2 * D / Real.pi / M) * θ := by
      dsimp only [θ]
      field_simp [Real.pi_ne_zero, hM.ne', hgPos.ne'] <;> ring

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance ratioDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance ratioFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X f)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X f ho)

/-- The actual trimmed leaf/root mass ratio, for every compatible lift of
the original retained cut, is bounded by the same measurable WP statistic. -/
theorem actual_retained_leaf_root_mass_ratio_le
    (hg : 1 ≤ g) (hn : 0 < n) (p : Fin (T.cut o).components → ℍ)
    (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin r → Finset (Fin (T.cut o).components)) (b τ δ : ℝ) (hb : 0 ≤ b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hbπ : b ≤ Real.pi / 3) (hδ : δ ≤ b / 4)
    (hlen : ∀ e, H.length (f e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (f e) = some ((T.cut o).cuspSet (U e)))
    (hbad : X ∉ retainedBudgetBadEvent T g n τ δ) :
    selectedNativeCapMass A T AC o X f l p U (actualTrimmedAmbient l.group F b) b τ /
      nativeRetainedRootMass A T AC o X f l p U b τ ≤
      shortEligibleCapArea H X τ δ / (Real.pi * (n : ℝ) / 2) := by
  let K := actualTrimmedAmbient l.group F b
  have hfull := actual_retained_full_area_le T A AC Cuts o X f ho l p hp hY
    U K b τ δ hδ hlen hside hgen hlabel
  have hleaf : selectedNativeCapMass A T AC o X f l p U K b τ ≤
      shortEligibleCapArea H X τ δ := by
    refine le_trans ?_ hfull
    unfold selectedNativeCapMass
    apply Finset.sum_le_sum
    intro e _
    obtain ⟨harea, hmask⟩ := SourceBranchArea.original_native_planar_branch_area
      A T AC Cuts o X f ho l p hp hY e (U e) (hside e) (hgen e)
    unfold nativeSideMass
    simp only [preimage_univ]
    rw [harea]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmask K)
  have hroot := native_retained_root_mass_ge_half_of_not_mem A T AC Cuts o X f ho l
    hg p hp hY U b τ δ hb hsmall hbπ hδ hlen hside hgen hlabel hbad
  have htotal := actual_trimmed_area_cusp_lower T A AC o X f ho l
    hg b δ hb hsmall hbπ hδ hlen
  have hlower := (div_le_div_of_nonneg_right htotal (by norm_num : 0 ≤ (2 : ℝ))).trans hroot
  have hpos : 0 < Real.pi * (n : ℝ) / 2 := by positivity
  exact (div_le_div_of_nonneg_right hleaf (hpos.trans_le hlower).le).trans
    (div_le_div_of_nonneg_left (shortEligibleCapArea_nonneg H X τ δ) hpos hlower)

end WP.V5.Stage1.PruningRetainedGoodEvent
