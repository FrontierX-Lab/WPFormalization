import Papers.WP.Proof.Spectral.WeilPetersson.LiteralMovingOrderedLocalization
import Papers.WP.Proof.Spectral.WeilPetersson.MovingPantsProbability

/-! The physical K.17 localization of the same original ordered eigenvalues. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

universe u v w t

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory WP.Probability WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.CoreSL WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut WP.Geometry.HyperbolicModel FiniteCut
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualConjugation
open WP.V5.Spectral.FullMultiplicity
open WP.V5.Spectral.FunnelModes
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.ActualPointProcessMatching
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

/-- The first `j` positive ranks of the given original enumeration,
with simple real modes and the corresponding pairwise disjoint K.17
neighborhoods on the same quotient. -/
def MovingPantsOrderedLocalization
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    {A : AmbientRealization H} {T : MulticurveTopology.{u, v, w, t} G H}
    {AC : AmbientCurveCompatibility A T} {B : SourceBundle A AC.complete_domain}
    {W : ClassicalWPSource B} (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (hG : SourceGraphCertificates W) (S : SpectralGeometry H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (ε area : ℝ) : Prop :=
  ∃ hs : WP.Stable g n,
    let Γ := (sourceLift W g n hs X).group
    letI : DiscreteTopology Γ := sourceLift_discrete W g n hs X
    letI : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
    let L := ActualOperator.laplacian Γ (hG g n hs X)
    ∃ (k : ℕ) (o : T.Orbit g n k) (γ : Fin k → H.Primitive g n X) (hγ : T.orbitMem o X γ),
      let B₀ := A.model g n X
      let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves
        (sourceLift W g n hs X) (physicalCut A X γ)
      ∃ z : Fin k → ℍ, (∀ i, z i ∈ cutOpen Γ F) ∧
      MovingPantsAtlas (AC := AC) W Cuts hs o X γ hγ z ∧
      let V (i : Fin k) :=
        ambientMap Γ F (z i) '' coreNeighborhood Γ F (z i) (edgeGoodRadius g (cuspScale g n))
      ∃ (m : Fin j ↪ Fin k) (e : Fin j → ActualOperator.LowEnergy)
        (p φ : Fin j → ActualOperator.H Γ) (U : Fin j → Set (OrbitSurface Γ)),
        Pairwise (fun i l => Disjoint (V (m i)) (V (m l))) ∧
        ∀ i, S.positiveEigenvalue X (i.val + 1) = some (e i).val ∧
          IsOpen (V (m i)) ∧ MeasurableSet (U i) ∧ U i ⊆ V (m i) ∧
          OrbitSurface.area Γ (V (m i)) ≤ ENNReal.ofReal area ∧
          (∀ᵐ y ∂OrbitSurface.area Γ, y ∉ U i → p i y = 0) ∧
          p i ∈ L.domain ∧ ‖p i‖ = 1 ∧ φ i ∈ eigenspace L (e i).val ∧ ‖φ i‖ = 1 ∧
          actualConjugate Γ (φ i) = φ i ∧
          Module.finrank ℂ (eigenspace L (e i).val) = 1 ∧ ‖p i - φ i‖ ≤ ε ∧
          (∀ v : ActualOperator.H Γ, v ∈ eigenspace L (e i).val → ‖v‖ = 1 →
            actualConjugate Γ v = v → v = φ i ∨ v = -φ i) ∧
          NormalizedTransplantedK17GroundState Γ (V (m i)) g (cuspScale g n)
            (modelEnergy (H.length (γ (m i)))) (H.length (γ (m i))) (p i) ∧
          |(e i).val - modelEnergy (H.length (γ (m i)))| ≤ ε * (cuspScale g n) ^ 2

/-- Forgetting the leaf data gives the original rank statement with the same witnesses. -/
theorem MovingPantsOrderedLocalization.toOriginal
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    {A : AmbientRealization H} {T : MulticurveTopology.{u, v, w, t} G H}
    {AC : AmbientCurveCompatibility A T} {B : SourceBundle A AC.complete_domain}
    {W : ClassicalWPSource B} {Cuts : ActualCutRealizationData A T AC.complete_domain}
    {hG : SourceGraphCertificates W} {S : SpectralGeometry H}
    {g n : ℕ} {X : G.Moduli g n (fun _ => 0)} {j : ℕ} {ε area : ℝ}
    (h : MovingPantsOrderedLocalization (AC := AC) Cuts hG S X j ε area) :
    OriginalMovingOrderedLocalization (AC := AC) hG S X j ε area := by
  obtain ⟨hs, k, o, γ, hγ, z, hz, _, modes⟩ := h
  exact ⟨hs, k, o, γ, hγ, z, hz, modes⟩

set_option maxHeartbeats 3000000 in
-- The source prefix is identified with the exact original eigenvalue ranks.
/-- Match the original spectral ranks to the same simultaneously localized
modes using their actual eigenspace dimensions and the repeated S catalogue. -/
theorem moving_pants_prefix_orders_ranks
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG) (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S)
    {T : MulticurveTopology.{u, v, w, t} G H} {AC : AmbientCurveCompatibility A.ambient T}
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    {g n j : ℕ} {ε area : ℝ} (X : G.Moduli g n (fun _ => 0))
    (h : MovingPantsPrefix (AC := AC) Cuts hG g n X j ε area) :
    MovingPantsOrderedLocalization (AC := AC) Cuts hG S X j ε area := by
  classical
  obtain ⟨hs, s, hsPos, hsLt, k, o, γ, hγ, hjk, z, hz,
    hAtlas, e, p, φ, U, heInj, hDis, hRange, hTrials⟩ := h
  let Γ := (sourceLift W g n hs X).group
  let : DiscreteTopology Γ := sourceLift_discrete W g n hs X
  let : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
  let L := ActualOperator.laplacian Γ (hG g n hs X)
  have hE (i : Fin k) : 0 < (e i).val ∧ (e i).val ≤ s ∧ IsEigenvalue L (e i).val := by
    have hi : e i ∈ range e := mem_range_self i
    rw [hRange] at hi
    exact hi
  have hCard (i : Fin k) : Nat.card (ExactIndex S X (e i).val) = 1 := by
    rw [← actual_eigenspace_finrank_eq_exact_count A S R B W hG g n hs X
      (e i).val (hE i).1 (e i).property.2]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hDimension, _⟩ := hTrials i
    exact hDimension
  let I := {r : ℕ | ∃ ell : ℝ, S.positiveEigenvalue X r = some ell ∧ ell ≤ s}
  let : Finite I := (R.finite_below g n X s hsLt).to_subtype
  let listed (i : Fin k) : ExactIndex S X (e i).val :=
    Classical.choice ((Nat.card_eq_one_iff_unique.mp (hCard i)).2)
  let includeIndex (i : Fin k) : I := ⟨(listed i).val, (e i).val, (listed i).property, (hE i).2.1⟩
  have hInclude : Function.Injective includeIndex := by
    intro i l hil
    have he : (listed i).val = (listed l).val := congrArg Subtype.val hil
    have hx := (listed l).property
    rw [← he] at hx
    exact heInj (Subtype.ext (Option.some.inj ((listed i).property.symm.trans hx)))
  have hCount : j ≤ huangPositiveCount S X s := by
    have hk := Nat.card_le_card_of_injective includeIndex hInclude
    rw [Nat.card_fin] at hk
    exact hjk.trans hk
  let b : ActualOperator.LowEnergy := ⟨s, hsPos.le, hsLt⟩
  have hPrefix : (sourceActualPoint W hG Q g n X).toMeasure (Iic b) =
    (huangPositiveCount S X s : ℝ≥0∞) := by
    rw [sourceActualPoint_of_stable W hG Q g n hs]
    exact WP.V5.Spectral.PositiveBudgets.actual_prefix_eq_count A.ambient B W S
      (WP.V5.AmbientSpectral.AmbientSpectralRealization.ofLegacy R) hG g n hs X s hsLt
  have hRank (i : Fin j) : originalCriticalEnergy S X i.val ≤ s := by
    rw [← source_orderedCriticalEnergy_eq_original A B W hG Q S R hs X i.val]
    apply (orderedCriticalEnergy_le_iff _ i.val b).mpr
    rw [hPrefix, Nat.cast_lt]
    exact i.isLt.trans_le hCount
  have hMatch (i : Fin j) : ∃ r : Fin k, S.positiveEigenvalue X (i.val + 1) = some (e r).val := by
    have hi := hRank i
    obtain ⟨ell, hValue, hlt⟩ := (originalCriticalEnergy_present S X i.val).mp (hi.trans_lt hsLt)
    rw [originalCriticalEnergy, hValue, Option.getD_some, min_eq_left hlt.le] at hi
    have hpos := S.positive X _ ell hValue
    let a : ActualOperator.LowEnergy := ⟨ell, hpos.le, hlt⟩
    have hEig : IsEigenvalue L ell := by
      intro hBot
      have hDim := actual_eigenspace_finrank_eq_exact_count A S R B W hG g n hs X ell hpos hlt
      change Module.finrank ℂ (eigenspace L ell) = _ at hDim
      change eigenspace L ell = ⊥ at hBot
      rw [hBot, finrank_bot] at hDim
      have hPos : 0 < Nat.card (ExactIndex S X ell) :=
        Nat.card_pos_iff.mpr ⟨⟨⟨i.val + 1, hValue⟩⟩, exactIndex_finite A S R X ell hlt⟩
      exact hPos.ne' hDim.symm
    have ha : a ∈ range e := by
      rw [hRange]
      exact ⟨hpos, hi, hEig⟩
    obtain ⟨r, hr⟩ := ha
    exact ⟨r, (congrArg Subtype.val hr).symm ▸ hValue⟩
  choose m hm using hMatch
  have hInj : Function.Injective m := by
    intro i l hi
    have hSi := hm i
    rw [hi] at hSi
    let i₀ : ExactIndex S X (e (m l)).val := ⟨i.val + 1, hSi⟩
    let l₀ : ExactIndex S X (e (m l)).val := ⟨l.val + 1, hm l⟩
    let : Subsingleton (ExactIndex S X (e (m l)).val) :=
      (Nat.card_eq_one_iff_unique.mp (hCard (m l))).1
    have hij := congrArg Subtype.val (Subsingleton.elim i₀ l₀)
    exact Fin.ext (Nat.succ.inj hij)
  exact ⟨hs, k, o, γ, hγ, z, hz, hAtlas, ⟨m, hInj⟩, e ∘ m, p ∘ m, φ ∘ m, U ∘ m,
    fun _ _ hne => hDis (hInj.ne hne), fun i => ⟨hm i, hTrials (m i)⟩⟩

set_option maxHeartbeats 3000000 in
-- The localization assembles the original rank events and physical neighborhoods.
/-- The original simultaneous cutoff localization applies to the first
fixed ranks, on measurable events with their original WP probabilities. -/
theorem moving_pants_ordered_localization
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (Q : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u, v, w, t} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ g in atTop, movingLocalizedAreaBound n g ≤ (g:ℝ) ^ δ) ∧
    ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 1) ∧
      ∀ g X, X ∈ E g →
        MovingPantsOrderedLocalization (AC := AC) Cuts
          (closed_source_graph_certificates W) S X j ε (movingLocalizedAreaBound n g) := by
  let hG := closed_source_graph_certificates W
  have hs03 : WP.Stable 0 3 := by norm_num [WP.Stable]
  obtain ⟨hArea, hProb⟩ :=
    moving_pants_prefix_probability A B W D T AC Cuts RG MI
    FunnelLongWaist.literalFunnelFamily hs03 hG Q S R b
    SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics n hc hclog j ε hε
  obtain ⟨E, hMeas, hOne, hPrefix⟩ := moving_pants_prefix_measurable
    (AC := AC) Cuts hG Q n j ε hProb
  exact ⟨hArea, E, hMeas, hOne, fun g X hX =>
    moving_pants_prefix_orders_ranks A B W hG Q S R Cuts X (hPrefix g X hX)⟩

end WP.V5.Task2.CriticalMoving.Wrappers
