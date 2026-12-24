import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapTightVolumes
import Papers.WP.Proof.Tight.ZeroFreeBoundaryVolume

/-! The uniform fixed-positive-cuff WP expectation on the protected
rank-one cap catalogue. The sum retains the actual cut lengths, the
labelled cusp allocation and the original outer cuff. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace WP.V5.Stage1.PruningAttachment
open WP.External WP.RandomGeometry WP.TightMoments

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {T : TightRegions G} {H : HyperbolicCurveGeometry.{u,v,w} G}
  {Q : TightGeodesicGeometry G T H} (A : TightMulticurveTopology.{u,v,w,z} G T H Q)

private def capAttachmentLengthWeight (k l : ℕ) (t : ℝ) : ℝ :=
  (2*((l : ℝ)-1)/((k : ℝ)-1))^2 * (Real.pi/t)

private def capTightAttachmentMark (k l : ℕ) (δ : ℝ) (x : Fin 1 → ℝ) : ℝ≥0∞ :=
  if x 0 ∈ Ioc 0 δ then ENNReal.ofReal (capAttachmentLengthWeight k l (x 0)) else 0

private theorem measurable_capTightAttachmentMark (k l : ℕ) (δ : ℝ) :
    Measurable (capTightAttachmentMark k l δ) := by
  unfold capTightAttachmentMark capAttachmentLengthWeight
  exact (by fun_prop : Measurable (fun x : Fin 1 → ℝ =>
    ENNReal.ofReal ((2*((l : ℝ)-1)/((k : ℝ)-1))^2 * (Real.pi/x 0)))).ite
      (measurableSet_Ioc.preimage (measurable_pi_apply 0)) measurable_const

/-- The positive majorant from (Q.7) on the original fixed-boundary
protected orbit sum before its further geometric identification. -/
def capTightAttachmentMajorant (k : ℕ) (L δ : ℝ)
    (X : TightSurface G 0 (k+1) 0 (capProtectedLengths k L) (fun _ : Fin 0 => 0)) : ℝ≥0∞ :=
  ∑ o : CapSeparatingOrbit A k,
    A.orbitSum o.val (capTightAttachmentMark k (cutLeafLabels A o).card δ) X

private def capCutVolume (k l : ℕ) (L t : ℝ) : ℝ :=
  wpVolume G 0 (k-l+2) (activeBoundaryLengths (show 2 ≤ k-l+2 by omega) ![L,t]) *
    wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t))

private theorem capTightAttachment_single_integral
    (B : BuddZonneveldTransform G T) (I : BuddLionsTightIntegration G T H Q A)
    {k : ℕ} (hk : 2 ≤ k) (L δ : ℝ) (hL : 0 ≤ L) (o : CapSeparatingOrbit A k) :
    let l := (cutLeafLabels A o).card
    (∫⁻ X : TightSurface G 0 (k+1) 0 (capProtectedLengths k L) (fun _ : Fin 0 => 0),
      A.orbitSum o.val (capTightAttachmentMark k l δ) X
      ∂G.wpMeasure 0 (k+1+0) (Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0))) =
      I.coefficient o.val *
        ∫⁻ t in Ioc (0:ℝ) δ,
          ENNReal.ofReal (capAttachmentLengthWeight k l t * capCutVolume (G:=G) k l L t * t) := by
  dsimp only
  let l := (cutLeafLabels A o).card
  have hL' : ∀ i, 0 ≤ capProtectedLengths k L i :=
    activeBoundaryLengths_nonneg _ _ (fun _ => hL)
  rw [zero_free_orbit_integral_of_fixed_lengths T B I o.val (by unfold Stable; omega)
    (capProtectedLengths k L) hL' _ (measurable_capTightAttachmentMark k l δ)]
  congr 1
  have hOrth : MeasurableSet {x : Fin 1 → ℝ | ∀ i, 0 ≤ x i} := by
    change MeasurableSet {x : Fin 1 → ℝ | ∀ i, x i ∈ Ici (0:ℝ)}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)
  calc
    _ = ∫⁻ x : Fin 1 → ℝ in {x | ∀ i, 0 ≤ x i},
        (Ioc (0:ℝ) δ).indicator (fun t =>
          ENNReal.ofReal (capAttachmentLengthWeight k l t * capCutVolume (G:=G) k l L t * t)) (x 0) := by
      apply setLIntegral_congr_fun hOrth
      intro x hx
      have hx' : ∀ i, 0 ≤ x i := hx
      have he : x = fun _ => x 0 := by
        funext i
        exact congrArg x (Subsingleton.elim _ _)
      have hVol := capOrbit_protected_volumeProduct G A o L (x 0) hL (hx' 0)
      dsimp only at hVol
      conv_lhs at hVol => rw [← he]
      dsimp only
      rw [hVol, Fin.prod_univ_one]
      by_cases h : x 0 ∈ Ioc (0:ℝ) δ
      · rw [capTightAttachmentMark,ite_eq_left h,Set.indicator_of_mem h]
        have hw : 0 ≤ capAttachmentLengthWeight k l (x 0) := by
          unfold capAttachmentLengthWeight
          exact mul_nonneg (sq_nonneg _) (div_nonneg Real.pi_pos.le h.1.le)
        simp only [capCutVolume, l, ENNReal.ofReal_mul hw, ENNReal.ofReal_mul' h.1.le]
      · rw [capTightAttachmentMark,ite_eq_right h,Set.indicator_of_notMem h,zero_mul,zero_mul]
    _ = ∫⁻ t in Ici (0:ℝ), (Ioc (0:ℝ) δ).indicator (fun t =>
          ENNReal.ofReal (capAttachmentLengthWeight k l t * capCutVolume (G:=G) k l L t * t)) t := by
      let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
      have h := (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm.setLIntegral_comp_preimage_emb
        e.symm.measurableEmbedding (fun x => (Ioc (0:ℝ) δ).indicator (fun t =>
          ENNReal.ofReal (capAttachmentLengthWeight k l t * capCutVolume (G:=G) k l L t * t)) (x 0))
        {x : Fin 1 → ℝ | ∀ i, 0 ≤ x i}
      simpa [e, MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim, Ici] using h.symm
    _ = _ := by
      rw [setLIntegral_indicator measurableSet_Ioc]
      have hInter : Set.Ioc (0:ℝ) δ ∩ Set.Ici 0 = Set.Ioc 0 δ :=
        Set.inter_eq_left.mpr (fun t h => (Set.mem_Ioc.mp h).1.le)
      rw [hInter]


private theorem capProtectedLengths_append_zero (k : ℕ) (L : ℝ) :
    Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0) =
      capProtectedLengths k L := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
  change Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0) (Fin.castAdd 0 j) = _
  rw [Fin.append_left]
  rfl

private theorem capProtectedVolume_pos {k : ℕ} (hk : 2 ≤ k) (L : ℝ) (hL : 0 ≤ L) :
    0 < wpVolume G 0 (k+1+0) (Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0)) := by
  rw [capProtectedLengths_append_zero]
  have hs : Stable 0 (k+1) := by unfold Stable; omega
  have hC := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (k+1) hs (by omega)
  have hL' : ∀ i, 0 ≤ capProtectedLengths k L i :=
    activeBoundaryLengths_nonneg _ _ (fun _ => hL)
  have h := WP.V5.CoefficientsVolume.Continuation.geometric_boundary_majorant_nonempty P G
    0 (k+1) hs (by omega) _ hL'
  exact hC.trans_le (by simpa only [one_mul] using (le_div_iff₀ hC).mp h.1)

private theorem card_capRootCount_fiber {k a : ℕ} (ha : a ∈ Finset.Icc 1 (k-2))
    (hk : 2 ≤ k) :
    (Finset.univ.filter (fun o : CapSeparatingOrbit A k => k-(cutLeafLabels A o).card = a)).card =
      k.choose a := by
  have ha' := Finset.mem_Icc.mp ha
  have hEq (o : CapSeparatingOrbit A k) :
      k-(cutLeafLabels A o).card = a ↔ (cutLeafLabels A o).card = k-a := by
    have hb := (capSeparatingOrbitEquiv A k o).property
    change 2 ≤ (cutLeafLabels A o).card ∧ (cutLeafLabels A o).card < k at hb
    omega
  have he : Equiv {o : CapSeparatingOrbit A k // k-(cutLeafLabels A o).card = a}
      {o : CapSeparatingOrbit A k // (cutLeafLabels A o).card = k-a} :=
    (Equiv.refl (CapSeparatingOrbit A k)).subtypeEquiv hEq
  rw [← Fintype.card_subtype, Fintype.card_congr he,
    capSeparatingOrbit_card_leaf A (by omega) (by omega), Nat.choose_symm (by omega)]

/-- For every fixed physical outer length, the original all-protected
orbit majorant has mean at most Cδ under the normalized original WP
measure. The proof uses only the ordinary tight transform, cut law and
topological orbit classifier. -/
theorem capTightAttachment_expectation_le
    (B : BuddZonneveldTransform G T) (I : BuddLionsTightIntegration G T H Q A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 2 ≤ k → ∀ (L δ : ℝ),
      L ∈ Set.Icc 0 δ → δ ≤ 1 →
      Measurable (capTightAttachmentMajorant A k L δ) ∧
      (∫⁻ X, capTightAttachmentMajorant A k L δ X
        ∂((G.wpMeasure 0 (k+1+0)
            (Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0)) Set.univ)⁻¹ •
          G.wpMeasure 0 (k+1+0) (Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0)))) ≤ ENNReal.ofReal (C*δ) := by
  obtain ⟨C,hC,hUpper⟩ := planar_cap_attachment_volume_integral_le P G
  refine ⟨C,hC,?_⟩
  intro k hk L δ hL hδ
  let Lvec := Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0)
  let V := wpVolume G 0 (k+1+0) Lvec
  let μ := G.wpMeasure 0 (k+1+0) Lvec
  let F (a : ℕ) (t : ℝ) :=
    capAttachmentLengthWeight k (k-a) t * capCutVolume (G:=G) k (k-a) L t * t
  let J (a : ℕ) := ∫⁻ t in Ioc (0:ℝ) δ, ENNReal.ofReal (F a t / V)
  let r (o : CapSeparatingOrbit A k) := k-(cutLeafLabels A o).card
  have hMaps : ∀ o ∈ (Finset.univ : Finset (CapSeparatingOrbit A k)),
      r o ∈ Finset.Icc 1 (k-2) := by
    intro o _
    have hb := (capSeparatingOrbitEquiv A k o).property
    change 2 ≤ (cutLeafLabels A o).card ∧ (cutLeafLabels A o).card < k at hb
    exact Finset.mem_Icc.mpr ⟨by dsimp [r]; omega, by dsimp [r]; omega⟩
  have hm (o : CapSeparatingOrbit A k) :
      Measurable (A.orbitSum o.val (capTightAttachmentMark k (cutLeafLabels A o).card δ)
        (L:=capProtectedLengths k L) (K:=fun _ : Fin 0 => 0)) :=
    I.orbitSum_measurable o.val _ _ _ (measurable_capTightAttachmentMark k _ δ)
  have hV : 0 < V := capProtectedVolume_pos hk L hL.1
  have hFin : μ Set.univ ≠ ⊤ := by
    change G.wpMeasure 0 (k+1+0) (Fin.append (capProtectedLengths k L)
      (fun _ : Fin 0 => 0)) Set.univ ≠ ⊤
    rw [capProtectedLengths_append_zero]
    exact G.finite_volume 0 (k+1) _ (by unfold Stable; omega)
      (activeBoundaryLengths_nonneg _ _ (fun _ => hL.1))
  have hM : μ Set.univ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hFin).symm
  have hInv : (ENNReal.ofReal V)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hV).ne'
  refine ⟨Finset.measurable_sum _ (fun o _ => hm o),?_⟩
  change (∫⁻ X, ∑ o : CapSeparatingOrbit A k,
    A.orbitSum o.val (capTightAttachmentMark k (cutLeafLabels A o).card δ) X
      ∂(μ Set.univ)⁻¹ • μ) ≤ _
  rw [lintegral_finsetSum _ (fun o _ => hm o)]
  calc
    _ ≤ ∑ o : CapSeparatingOrbit A k, J (r o) := by
      apply Finset.sum_le_sum
      intro o _
      have hb := (capSeparatingOrbitEquiv A k o).property
      change 2 ≤ (cutLeafLabels A o).card ∧ (cutLeafLabels A o).card < k at hb
      have hComp : k-r o = (cutLeafLabels A o).card := by dsimp [r]; omega
      have hInt := capTightAttachment_single_integral A B I hk L δ hL.1 o
      dsimp only at hInt
      rw [lintegral_smul_measure,smul_eq_mul,hM]
      change (ENNReal.ofReal V)⁻¹ * (∫⁻ X,
        A.orbitSum o.val (capTightAttachmentMark k (cutLeafLabels A o).card δ) X ∂μ) ≤ _
      rw [hInt]
      refine (mul_le_mul' le_rfl (mul_le_mul' (I.coefficient_le_one o.val) le_rfl)).trans_eq ?_
      rw [one_mul,← lintegral_const_mul' _ _ hInv]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t _
      simp only [F,hComp,ENNReal.ofReal_div_of_pos hV]
      rw [div_eq_mul_inv,mul_comm]
    _ = ∑ a ∈ Finset.Icc 1 (k-2), (k.choose a : ℝ≥0∞) * J a := by
      rw [← Finset.sum_fiberwise_of_maps_to' hMaps J]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [card_capRootCount_fiber A ha hk]
    _ ≤ ENNReal.ofReal (C*δ) := by
      refine le_trans ?_ (hUpper k hk L δ hL hδ)
      apply Finset.sum_le_sum
      intro a ha
      have ha' := Finset.mem_Icc.mp ha
      have hAdd : a+(k-a) = k := by omega
      have hChoose : (k.choose a : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [← lintegral_const_mul' _ _ hChoose]
      apply le_of_eq
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t _
      dsimp only
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have volEq {d e r' : ℕ} (he : d = e) (hd : r' ≤ d) (he' : r' ≤ e)
          (X : Fin r' → ℝ) :
          wpVolume G 0 d (activeBoundaryLengths hd X) =
            wpVolume G 0 e (activeBoundaryLengths he' X) := by
        subst e
        rfl
      have hRootVolume := volEq (show k-(k-a)+2 = a+2 by omega)
        (show 2 ≤ k-(k-a)+2 by omega) (show 2 ≤ a+2 by omega) ![L,t]
      have hDenVolume := volEq (show k+1+0 = a+(k-a)+1 by omega)
        (show 1 ≤ k+1+0 by omega) (show 1 ≤ a+(k-a)+1 by omega) (fun _ => L)
      simp only [F, capCutVolume, capAttachmentLengthWeight, planarCapWPAllocationRatio,
        V, Lvec, capProtectedLengths_append_zero, capProtectedLengths]
      rw [hRootVolume,hDenVolume]
      have hChooseEq : (Nat.choose (a+(k-a)) a : ℝ) = (Nat.choose k a : ℝ) := by rw [hAdd]
      rw [hChooseEq]
      ring

/-- The same fixed-cuff sum on the original finite short primitive
catalogue. The rank-one orbit determines the side away from the outer cuff,
so its literal cusp labels supply the attachment weight. -/
def capPrimitiveAttachmentMajorant (k : ℕ) (L δ : ℝ)
    (X : TightSurface G 0 (k+1) 0 (capProtectedLengths k L) (fun _ : Fin 0 => 0)) : ℝ≥0∞ :=
  ∑ γ ∈ Q.shortPrimitive X δ, ∑ o : CapSeparatingOrbit A k,
    if A.orbitMem o.val X (fun _ => γ.val) then
      capTightAttachmentMark k (cutLeafLabels A o).card δ (fun _ => Q.length γ.val)
    else 0

/-- No cap curves or length weights are lost by passing from protected
orbits to the finite primitive catalogue of the same WP cap. -/
theorem capPrimitiveAttachmentMajorant_eq (k : ℕ) (L δ : ℝ)
    (X : TightSurface G 0 (k+1) 0 (capProtectedLengths k L) (fun _ : Fin 0 => 0)) :
    capPrimitiveAttachmentMajorant A k L δ X = capTightAttachmentMajorant A k L δ X := by
  classical
  let Γ := Q.Geodesic 0 (k+1) 0 (capProtectedLengths k L) (fun _ : Fin 0 => 0) X
  let tuple : {γ : Γ // Q.primitive γ} ↪ (Fin 1 → Γ) :=
    ⟨fun γ _ => γ.val, fun _ _ h => Subtype.ext (congrFun h 0)⟩
  rw [capPrimitiveAttachmentMajorant, capTightAttachmentMajorant, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  let F := capTightAttachmentMark k (cutLeafLabels A o).card δ
  let w (q : Fin 1 → Γ) : ℝ≥0∞ := if A.orbitMem o.val X q then F (fun i => Q.length (q i)) else 0
  change (∑ γ ∈ Q.shortPrimitive X δ, w (tuple γ)) = ∑' q, w q
  rw [← Finset.sum_map]
  symm
  refine tsum_eq_sum (s := (Q.shortPrimitive X δ).map tuple) ?_
  intro q hout
  by_cases ho : A.orbitMem o.val X q
  · by_cases hlen : Q.length (q 0) ∈ Ioc 0 δ
    · have hp := ((A.orbit_good o.val ho).2.1 0).1
      let γ : {γ : Γ // Q.primitive γ} := ⟨q 0, hp⟩
      have hm : γ ∈ Q.shortPrimitive X δ := (Q.mem_shortPrimitive X δ γ).mpr hlen.2
      exact (hout (Finset.mem_map.mpr ⟨γ, hm, funext fun i =>
        congrArg q (Subsingleton.elim (0 : Fin 1) i)⟩)).elim
    · simp only [w, ho, ite_true, F, capTightAttachmentMark, hlen, ite_false]
  · simp only [w, ho, ite_false]

/-- The uniform `Cδ` bound for the original fixed-cuff primitive
catalogue, with the inherited cuff and cusp labels in the summands. -/
theorem capPrimitiveAttachment_expectation_le
    (B : BuddZonneveldTransform G T) (I : BuddLionsTightIntegration G T H Q A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 2 ≤ k → ∀ (L δ : ℝ),
      L ∈ Set.Icc 0 δ → δ ≤ 1 →
      Measurable (capPrimitiveAttachmentMajorant A k L δ) ∧
      (∫⁻ X, capPrimitiveAttachmentMajorant A k L δ X
        ∂((G.wpMeasure 0 (k+1+0)
            (Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0)) Set.univ)⁻¹ •
          G.wpMeasure 0 (k+1+0) (Fin.append (capProtectedLengths k L) (fun _ : Fin 0 => 0)))) ≤
        ENNReal.ofReal (C*δ) := by
  obtain ⟨C, hC, h⟩ := capTightAttachment_expectation_le A B I
  refine ⟨C, hC, fun k hk L δ hL hδ => ?_⟩
  have hEq : capPrimitiveAttachmentMajorant A k L δ = capTightAttachmentMajorant A k L δ :=
    funext (capPrimitiveAttachmentMajorant_eq A k L δ)
  rw [hEq]
  exact h k hk L δ hL hδ

end WP.V5.Stage1.PruningAttachment
