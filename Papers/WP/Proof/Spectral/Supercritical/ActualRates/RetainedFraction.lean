import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Fraction

/-! A single WP event controls the retained leaf mass for every valid native
cut in the bounded-density proof of Theorem 17.1. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter Set MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.EligibleCapMass
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

universe u v w z

/-- Outside a measurable set whose WP probability tends to zero, the original
retained leaf mass fraction is at most ε simultaneously for every admissibly
trimmed and labeled physical cut. The event uses the literal cutoff τ in
(17.4) and needs no measurable choice of cut or Neumann gap assumption. -/
theorem actual_retained_mass_fraction_negligible {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (M : ℝ) (hM : 0 < M)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g) (C_M ε : ℝ) (hε : 0 < ε) :
    let τ := fun g => (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).2.2.2.2
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) ∧
      ∀ g : ℕ, 2 ≤ g → ∀ (X : G.Moduli g (n g) (fun _ => 0)), X ∉ Bad g →
        ∀ {k : ℕ} (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X)
          (ho : T.orbitMem o X κ) (l : SL2Lift (sourceDeck (A.model g (n g) X).surface)),
        let B := A.model g (n g) X
        let hc := AC.complete_domain g (n g) X
        let := source_lift_discrete B.surface l
        let := source_lift_free B.surface l
        let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
        let R := CutComponentRealization.piece (Cuts.cut o X κ ho)
        ∀ (p : Fin (T.cut o).components → ℍ), (∀ c, p c ∈ cutOpen l.group F) →
          (∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model) →
          ∀ (U : Fin k → Finset (Fin (T.cut o).components)) (b δ : ℝ),
          0 ≤ b → b ≤ (2 * Real.exp 1)⁻¹ → b ≤ Real.pi / 3 → δ ≤ b / 4 →
          (∀ e, H.length (κ e) ≤ δ) → (∀ e, (T.cut o).IsSide e (U e)) →
          (∀ e, (T.cut o).SideGenus (U e) 0) →
          (∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e))) →
          selectedNativeCapFraction A T AC o X κ l p U b (τ g) ≤ ε := by
  dsimp only
  let τ := fun g => (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).2.2.2.2
  obtain ⟨hτ,hτlim⟩ := literal_supercritical_tau_tendsto n hn C_M
  obtain ⟨hmeas,hsmall⟩ := actual_eligible_cap_area_negligible H T MI M hM n hn hDensity τ
    hτ hτlim (ε * Real.pi) (mul_pos hε Real.pi_pos)
  refine ⟨fun g => {X | ε * Real.pi < eligibleCapAreaBudget H X (τ g) / (g : ℝ)},
    hmeas,hsmall,?_⟩
  intro g hg X hgood k o κ ho l p hp hY U b δ hb hB hbπ hδ hlen hside hgen hlabel
  have hgp : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hgood' : eligibleCapAreaBudget H X (τ g) / (g : ℝ) ≤ ε * Real.pi :=
    le_of_not_gt hgood
  have hMass := actual_selected_native_cap_fraction_le A T AC Cuts o X κ ho l hg
    p hp hY U b (τ g) δ hb hB hbπ hδ hlen hside hgen hlabel
  apply hMass.trans
  apply (div_le_iff₀ (mul_pos Real.pi_pos hgp)).mpr
  calc
    _ ≤ (ε * Real.pi) * (g : ℝ) := (div_le_iff₀ hgp).mp hgood'
    _ = _ := by ring

end WP.V5.Stage1.SupercriticalActualRates
