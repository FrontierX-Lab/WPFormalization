import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeModelMean

/-! A single original interval Campbell slot and the difference of the two
full model prefixes are the same physical catalogue, including endpoints. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set WP.External WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeScalarProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.LocalizedLowerCount WP.V5.Critical.DisjointPants

private theorem one_ordered_waist_interval_count {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,uT} G H) {g n : ℕ} (X : G.Moduli g n (fun _=>0))
    (s t L : ℝ) (hst : s ≤ t) (htL : t ≤ L) :
    windowCount T X L (fun _ : Fin 1 => Ioc s t) = H.pantsCount X t-H.pantsCount X s := by
  classical
  let p := H.shortPlanar X 2 t
  let q := H.shortPlanar X 2 s
  have hQP : q ⊆ p := by
    intro γ hγ
    obtain ⟨hLen,hCusp⟩ := (H.mem_shortPlanar X 2 s γ).mp hγ
    exact (H.mem_shortPlanar X 2 t γ).mpr ⟨hLen.trans hst,hCusp⟩
  let C := {γ : OrderedTuple T (r:=1) X L // ∀ i, H.length (γ.val.val i) ∈ Ioc s t}
  let e : C ≃ ↥(p \ q) := {
    toFun := fun κ => by
      let γ := κ.val.val.val 0
      have hIn := κ.property 0
      have hCusp := ((H.mem_shortPlanar X 2 L γ).mp (κ.val.val.property.2 0)).2
      exact ⟨γ,Finset.mem_sdiff.mpr ⟨(H.mem_shortPlanar X 2 t γ).mpr ⟨hIn.2,hCusp⟩,
        fun h => (not_le_of_gt hIn.1) ((H.mem_shortPlanar X 2 s γ).mp h).1⟩⟩
    invFun := fun γ => by
      have h := Finset.mem_sdiff.mp γ.property
      have ht := ((H.mem_shortPlanar X 2 t γ.val).mp h.1).1
      have hCusp := ((H.mem_shortPlanar X 2 t γ.val).mp h.1).2
      have hLen : s < H.length γ.val := lt_of_not_ge fun hLen => h.2 ((H.mem_shortPlanar X 2 s γ.val).mpr ⟨hLen,hCusp⟩)
      exact ⟨⟨⟨fun _ => γ.val,fun _ _ _ => Subsingleton.elim _ _,
        fun _ => (H.mem_shortPlanar X 2 L γ.val).mpr ⟨ht.trans htL,hCusp⟩⟩,
        fun i j h => (h (Subsingleton.elim i j)).elim⟩,fun _ => ⟨hLen,ht⟩⟩
    left_inv := by
      intro κ
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    right_inv := fun _ => Subtype.ext rfl }
  change Nat.card C = H.planarCount X 2 t-H.planarCount X 2 s
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_sdiff,Finset.inter_eq_left.mpr hQP]
  exact congrArg₂ (· - ·) (H.planarCount_eq_card X 2 t).symm (H.planarCount_eq_card X 2 s).symm

/-- The one-slot count in the mixed Campbell identity is exactly the
interval count of the original model spectrum (the difference of its closed
upper tails). The common input window may be wider than this interval. -/
theorem moving_edge_one_interval_eq_model_count_difference {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,uT} G H) {g n : ℕ} (X : G.Moduli g n (fun _=>0))
    (a₀ a b c : ℝ) (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hab : a < b) (hc : 0 < c) (hB : b*c^2 < 1/4) :
    windowCount T X (edgeWaistCutoff a₀ c)
      (fun _ : Fin 1 => Ioc (edgeWaistCutoff b c) (edgeWaistCutoff a c)) =
      pantsEnergyCount H X (1/4-a*c^2)-pantsEnergyCount H X (1/4-b*c^2) := by
  have ha' := ha₀.trans_le ha
  have hb' := ha'.trans hab
  have ht (d : ℝ) (hd : d ≤ b) : d*c^2 < 1/4 :=
    (mul_le_mul_of_nonneg_right hd (sq_nonneg c)).trans_lt hB
  have hPrefix (d : ℝ) (hd : 0 < d) (hdb : d ≤ b) :
      pantsEnergyCount H X (1/4-d*c^2) = H.pantsCount X (edgeWaistCutoff d c) := by
    apply pantsEnergyCount_eq_prefix
    intro s hs
    rw [modelEnergy_eq_quarter_sub_waistProfile]
    have he := Set.ext_iff.mp (moving_edge_model_superlevel_Icc d c hd hc (ht d hdb)) s
    change (0 ≤ s ∧ d ≤ waistProfile s/c^2) ↔ (0 ≤ s ∧ s ≤ edgeWaistCutoff d c) at he
    rw [and_iff_right hs,and_iff_right hs,le_div_iff₀ (sq_pos_of_pos hc)] at he
    exact (sub_le_sub_iff_left (1/4:ℝ)).trans he
  have hAnti (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hvb : v ≤ b) : edgeWaistCutoff v c ≤ edgeWaistCutoff u c := by
    have hv := hu.trans_le huv
    have hs := actual_waist_threshold_exact _ _ hv hc (ht v hvb)
    have he : edgeWaistCutoff v c ∈ {s : ℝ | 0 ≤ s ∧ u ≤ waistProfile s/c^2} := by
      refine ⟨hs.1.le,(le_div_iff₀ (sq_pos_of_pos hc)).mpr ?_⟩
      rw [hs.2]
      exact mul_le_mul_of_nonneg_right huv (sq_nonneg c)
    rw [moving_edge_model_superlevel_Icc u c hu hc (ht u (huv.trans hvb))] at he
    exact he.2
  rw [hPrefix a ha' hab.le,hPrefix b hb' le_rfl]
  exact one_ordered_waist_interval_count T X _ _ _ (hAnti a b ha' hab.le le_rfl) (hAnti a₀ a ha₀ ha hab.le)

end WP.V5.Stage1.LiteralCutTransplant
