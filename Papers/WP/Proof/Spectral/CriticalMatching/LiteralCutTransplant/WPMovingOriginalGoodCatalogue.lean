import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPantsMeasurable
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingBinFirstDiscard

/-! The original good-pants catalogue supplies the retained moving bins in
the mixed Poisson argument. The original marked suppression estimate is
still required for the mixed discarded mass. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Asymptotics WP.External
open scoped ENNReal NNReal _root_.Topology Classical
universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Probability
open WP.V5.Local WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeScalarProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Critical.DisjointPants

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (n : ℕ → ℕ)
  (l : ∀ g, WP.Stable g (n g) → ∀ X : G.Moduli g (n g) (fun _ => 0),
    SL2Lift (sourceDeck (A.model g (n g) X).surface))
  {d : ℕ} (a₀ : ℝ) (a b : Fin d → ℝ)

/-- The one original good catalogue and its physical half-open waist bins
for all sufficiently large genera. -/
def originalMovingGoodCounts (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) (i : Fin d) : ℕ :=
  if hg : 1 ≤ g then
    if hs : WP.Stable g (n g) then
      let c := cuspScale g (n g)
      (originalMovingGoodBin AC Cuts hg X (edgeWaistCutoff a₀ c) (l g hs X)
        (edgeGoodRadius g c) (Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c))).card
    else 0
  else 0

private theorem measurable_originalMovingGoodCounts (W : SourceBundle A AC.complete_domain) :
    ∀ᶠ g in atTop, Measurable (originalMovingGoodCounts AC Cuts n l a₀ a b g) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
  have h₁ : 1 ≤ g := by omega
  have hS : WP.Stable g (n g) := by unfold WP.Stable; omega
  apply measurable_pi_iff.mpr
  intro i
  simp only [originalMovingGoodCounts,dite_eq_left h₁,dite_eq_left hS]
  exact measurable_originalMovingGoodBin_card AC Cuts hS h₁ W (l g hS) _ _ _ measurableSet_Ioc

/-- The original measurable good bins carry their physical waists,
deficit windows, cusp labels and same-surface disjointness. -/
theorem originalMovingGoodCounts_certified_bins
    (W : SourceBundle A AC.complete_domain)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (ha₀ : 0 < a₀) (hMin : ∀ i, a₀ ≤ a i) (hab : ∀ i, a i < b i)
    (hDis : Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))) :
    let Good := originalMovingGoodCounts AC Cuts n l a₀ a b
    (∀ᶠ g in atTop, Measurable (Good g)) ∧
    (∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _=>0),
      ∃ γ : (Σ i : Fin d,Fin (Good g X i)) → H.Primitive g (n g) X,
        Function.Injective γ ∧
        (∀ p, waistProfile (H.length (γ p))/(cuspScale g (n g))^2 ∈ Ico (a p.1) (b p.1)) ∧
        (∀ p, ∃ U : Finset (Fin (n g)), H.planarSide (γ p) = some U ∧ U.card = 2) ∧
        (∀ p q, p ≠ q → T.disjoint (γ p) (γ q))) := by
  refine ⟨measurable_originalMovingGoodCounts AC Cuts n l a₀ a b W,?_⟩
  have hSmall (i : Fin d) : ∀ᶠ g in atTop, b i*(cuspScale g (n g))^2 < 1/4 := by
    have h := (hc.pow 2).const_mul (b i)
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hPos,Filter.eventually_all.mpr hSmall,eventually_ge_atTop (2 : ℕ)]
    with g hcPos hCut hg
  intro X
  have hg₁ : 1 ≤ g := by omega
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let c := cuspScale g (n g)
  let S := edgeWaistCutoff a₀ c
  let R := edgeGoodRadius g c
  let I (i : Fin d) := Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c)
  let C (i : Fin d) := originalMovingGoodBin AC Cuts hg₁ X S (l g hs X) R (I i)
  have hEq : originalMovingGoodCounts AC Cuts n l a₀ a b g X = fun i => (C i).card := by
    funext i
    simp only [originalMovingGoodCounts,dite_eq_left hg₁,dite_eq_left hs,C,S,R,I,c]
  rw [hEq]
  let γ (p : Σ i : Fin d,Fin (C i).card) := ((C p.1).equivFin.symm p.2).val
  have hγ (p : Σ i : Fin d,Fin (C i).card) : γ p ∈ C p.1 :=
    ((C p.1).equivFin.symm p.2).property
  have hWindow (p : Σ i : Fin d,Fin (C i).card) :
      waistProfile (H.length (γ p))/c^2 ∈ Ico (a p.1) (b p.1) := by
    have hm := ((mem_originalMovingGoodBin AC Cuts hg₁ X S (l g hs X) R (I p.1) (γ p)).mp (hγ p)).1
    change H.length (γ p) ∈ Ioc (edgeWaistCutoff (b p.1) c) (edgeWaistCutoff (a p.1) c) at hm
    rw [←moving_edge_model_interval_Ioc _ _ c (ha₀.trans_le (hMin p.1)) (hab p.1) hcPos (hCut p.1)] at hm
    exact hm.2
  have hInj : Function.Injective γ := by
    rintro ⟨i,k⟩ ⟨j,m⟩ he
    have hI : i = j := by
      by_contra hn
      have h2 := hWindow ⟨j,m⟩
      rw [←he] at h2
      exact Set.disjoint_left.mp (hDis hn) (hWindow ⟨i,k⟩) h2
    subst j
    exact congrArg (Sigma.mk i) ((C i).equivFin.symm.injective (Subtype.ext he))
  have hR : 0 ≤ R := by
    have hcPos' : 0 < c := hcPos
    unfold R edgeGoodRadius edgeRadius edgeTransition
    positivity
  refine ⟨γ,hInj,hWindow,?_,?_⟩
  · intro p
    obtain ⟨_,hM,_⟩ := (mem_originalMovingGoodBin AC Cuts hg₁ X S (l g hs X) R (I p.1) _).mp (hγ p)
    exact ((H.mem_shortPlanar X 2 S _).mp hM).2
  · intro p q hne
    obtain ⟨_,hM,hP⟩ := (mem_originalMovingGoodBin AC Cuts hg₁ X S (l g hs X) R (I p.1) _).mp (hγ p)
    obtain ⟨_,hN,_⟩ := (mem_originalMovingGoodBin AC Cuts hg₁ X S (l g hs X) R (I q.1) _).mp (hγ q)
    exact originalMovingPantsGood_disjoint AC Cuts hg₁ X S (l g hs X) R hR
      ⟨γ p,hM⟩ ⟨γ q,hN⟩ hP (hInj.ne hne)

/-- The actual moving model bins have the joint Poisson limit under the
remaining original mixed discard estimate. The retained bins and their
measurability, original waist witnesses, pairwise separation and first
discard are proved from the actual good catalogue. -/
theorem wp_moving_model_mixed_poisson_of_original_good_loss
    (W : SourceBundle A AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (ha₀ : 0 < a₀) (hMin : ∀ i, a₀ ≤ a i) (hab : ∀ i, a i < b i)
    (hDis : Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))))
    (hLoss : ∀ α : Fin d → ℕ, Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      let c := cuspScale g (n g)
      ((windowCount T X (edgeWaistCutoff a₀ c) (fun j =>
        let i := (movingBinSlot α j).1
        Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c)) -
        ∏ i, (originalMovingGoodCounts AC Cuts n l a₀ a b g X i).descFactorial (α i) : ℕ) : ℝ≥0∞)
          ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X i => let c := cuspScale g (n g)
        pantsEnergyCount H X (1/4 - a i * c^2) - pantsEnergyCount H X (1/4 - b i * c^2))
      (productPoissonMeasure (fun i => Real.toNNReal
        (edgeIntensityConstant/a i - edgeIntensityConstant/b i))) id  := by
  obtain ⟨hMeas,hGood⟩ := originalMovingGoodCounts_certified_bins AC Cuts n l a₀ a b W hc hPos ha₀ hMin hab hDis
  exact wp_moving_model_mixed_poisson_of_retained_tuple_loss T MI n hc hPos hLog d a₀ ha₀ a b hMin hab
    (originalMovingGoodCounts AC Cuts n l a₀ a b) hMeas hGood
    (moving_edge_first_bin_discard_of_mixed_loss T n hc hPos a₀ ha₀ a b hMin hab
      (originalMovingGoodCounts AC Cuts n l a₀ a b) hLoss) hLoss

end WP.V5.Stage1.LiteralCutTransplant
