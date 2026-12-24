import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMixedModel

/-! The first discarded model count is the order-one mixed Campbell loss.
The half-open boundaries and original counts agree exactly. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
open Set Filter MeasureTheory WP.External
open scoped ENNReal Topology

namespace WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof

/-- The printed first discard (K.12) on any physical bin is precisely the
corresponding order-one marked tuple loss, on the same retained count. -/
theorem moving_edge_first_bin_discard_of_mixed_loss
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,uT} G H)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    {d : ℕ} (a₀ : ℝ) (ha₀ : 0<a₀) (a b : Fin d → ℝ) (hMin : ∀ i,a₀≤a i) (hab : ∀ i,a i<b i)
    (Good : ∀ g, G.Moduli g (n g) (fun _=>0) → Fin d → ℕ)
    (hLoss : ∀ α : Fin d→ℕ, Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
      let c := cuspScale g (n g)
      ((windowCount T X (edgeWaistCutoff a₀ c) (fun j =>
        let i := (movingBinSlot α j).1
        Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c))-
        ∏ i,(Good g X i).descFactorial (α i):ℕ):ℝ≥0∞) ∂wpProbability G g (n g)) atTop (𝓝 0))
    (i : Fin d) : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
      let c := cuspScale g (n g)
      (((pantsEnergyCount H X (1/4-a i*c^2)-pantsEnergyCount H X (1/4-b i*c^2))-Good g X i:ℕ):ℝ≥0∞)
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  classical
  let α (j : Fin d) : ℕ := if j=i then 1 else 0
  let r := Fintype.card (Σ j : Fin d, Fin (α j))
  have hr : r=1 := by
    dsimp [r]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_eq_single i (fun j _ hne => by simp [α,hne])
      (fun h => (h (Finset.mem_univ i)).elim)]
    simp [α]
  have hSlot (j : Fin r) : (movingBinSlot α j).1=i := by
    by_contra hn
    have hs := (movingBinSlot α j).2.isLt
    simp [α,hn] at hs
  have hprod (m : Fin d → ℕ) : (∏ j,(m j).descFactorial (α j))=m i := by
    rw [Finset.prod_eq_single i (fun j _ hne => by simp [α,hne])
      (fun h => (h (Finset.mem_univ i)).elim)]
    simp [α]
  have hSmall : ∀ᶠ g in atTop, b i*(cuspScale g (n g))^2<1/4 := by
    have h := (hc.pow 2).const_mul (b i)
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  apply (hLoss α).congr'
  filter_upwards [hPos,hSmall] with g hCg hSmall
  let c := cuspScale g (n g)
  let J (j : Fin d) := Ioc (edgeWaistCutoff (b j) c) (edgeWaistCutoff (a j) c)
  have hJ : (fun j : Fin r => J (movingBinSlot α j).1)=fun _ => J i :=
    funext fun j => congrArg J (hSlot j)
  have hCount (X : G.Moduli g (n g) (fun _=>0)) :
      windowCount T X (edgeWaistCutoff a₀ c) (fun j : Fin r => J (movingBinSlot α j).1) =
        pantsEnergyCount H X (1/4-a i*c^2)-pantsEnergyCount H X (1/4-b i*c^2) := by
    rw [hJ,hr]
    exact moving_edge_one_interval_eq_model_count_difference T X a₀ (a i) (b i) c ha₀ (hMin i) (hab i) hCg hSmall
  apply lintegral_congr
  intro X
  change ((windowCount T X (edgeWaistCutoff a₀ c) (fun j : Fin r => J (movingBinSlot α j).1)-
    ∏ j,(Good g X j).descFactorial (α j):ℕ):ℝ≥0∞) =
    (((pantsEnergyCount H X (1/4-a i*c^2)-pantsEnergyCount H X (1/4-b i*c^2))-Good g X i:ℕ):ℝ≥0∞)
  rw [hCount X,hprod]

end WP.V5.Stage1.LiteralCutTransplant
