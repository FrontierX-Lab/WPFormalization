import Papers.WP.Proof.Tight.JointTightTransfer

/-! Estimates for the actual cusp-labelled orbits with stable filled cuts.
Only the topology of the ordinary multicurves enters this estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightRawBound

open Set Filter Finset MeasureTheory External TightMoments
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.Critical WP.Critical.CutGraphOrbits TightSeparating TightSeparating.RawCuts
open TightConnected TightLabelledCuts
open scoped _root_.Topology

variable {g n k Q : ℕ}

lemma scale_power (Y d : ℝ) (hY : Y ∈ Ico 0 y₀)
    (hs : tightParameterScale Y ≤ 2 * d) (k : ℕ) :
    r Y ^ k / (2 * Real.pi ^ 2) ^ k ≤ d ^ (2 * k) := by
  rw [← div_pow, pow_mul, ← tightParameterScale_square Y hY]
  apply pow_le_pow_left₀ (by positivity)
  have ht := tightParameterScale_pos Y hY
  nlinarith [pow_le_pow_left₀ ht.le hs 2]

universe w z
variable {H : HyperbolicCurveGeometry.{0, 0, w} jointGeometry}
    (A : MulticurveTopology.{0, 0, w, z} jointGeometry H)

theorem fixed (k : ℕ) (hk : 1 ≤ k) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n Q : ℕ, ∀ S : CutSkeleton k Q,
      ∀ t : Finset (Orbits A S (g := g) (n := n)), (∀ o ∈ t, Eligible A o.val) →
      ∀ x ∈ cutLengthBox k (L / tightScale ((n : ℝ) / (g : ℝ))),
      (∑ o ∈ t, childMass (A.cut o.val) x) / volumeModel jointTheory g n ≤
        C * tightScale ((n : ℝ) / (g : ℝ)) ^ (2 * k) / (g : ℝ) ^ (Q - 1) := by
  obtain ⟨C, hC, N, hs⟩ := separating_tight_value_genus_sum jointTheory k (2 * L)
  obtain ⟨B, hB, M, ht⟩ := TightTransfer.uniform jointTheory
  obtain ⟨N', hv⟩ := eventually_atTop.1
    (separating_volume_positive_eventually jointTheory jointGeometry)
  refine ⟨B * C, by positivity, max (max N M) (max N' 2), ?_⟩
  intro g hg n Q S t ho x hbox
  have hg2 : 2 ≤ g := by omega
  have hgpos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  let d := tightScale ((n : ℝ) / (g : ℝ))
  have hd : 0 < d := tightScale_pos _ (by positivity)
  by_cases h : t = ∅
  · simp only [h, sum_empty, zero_div]
    change 0 ≤ _ * d ^ _ / _
    positivity
  obtain ⟨o, hot⟩ := nonempty_iff_ne_empty.mpr h
  have hc := Fintype.card_congr (realization A S o).vertices
  simp only [Fintype.card_fin] at hc
  have hQ : 2 ≤ Q := (ho o hot).1.trans_eq hc
  have hQk : Q ≤ k + 1 := hc.ge.trans (CutGraph.components_le _ (A.cut_connected o.val))
  have hp := eligible_degree A S o hk
  have hv' := hv g (by omega) n
  rw [Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g n (by unfold Stable; omega)]
    at hv'
  obtain ⟨s, hx, K, hK, hT⟩ := ht g (by omega) n
  have hK0 := hK.1
  have hx' := inverseY_branch s ⟨hx.1.le, hx.2⟩
  have hr := r_pos _ hx'.1
  have hP : 0 < (2 * Real.pi ^ 2) ^ k := by positivity
  have hscale := scale_power _ d hx'.1 hT.1 k
  have ha := genera_spec A S t ho
  have hbox' (i : Fin k) : 0 ≤ tightParameterScale (inverseY s) * x i ∧
      tightParameterScale (inverseY s) * x i ≤ 2 * L := by
    have he : x i * d ≤ L := (le_div_iff₀ hd).mp (hbox.2 i)
    exact ⟨mul_nonneg (tightParameterScale_pos _ hx'.1).le (hbox.1 i),
      (mul_le_mul_of_nonneg_right hT.1 (hbox.1 i)).trans (by change 2 * d * x i ≤ _; nlinarith)⟩
  let y := lengths S.emptyCuspData x
  have hsum := hs g (by omega) Q hQ hQk S.degree hp S.sum_degree (genera A S t)
    (fun a hav => ⟨(ha a hav).1, (ha a hav).2.1, by have := (ha a hav).2.2; omega⟩)
    (inverseY s) hx'.1 y (fun _ _ => hbox' _)
  rw [hx'.2] at hsum
  refine (div_le_div_of_nonneg_right
    (TightLabelledCuts.sum_le A S x (fun i => hbox.1 i) t ho) hv'.le).trans ?_
  rw [sum_div]
  calc
    _ ≤ ∑ a ∈ genera A S t, (K * ((∏ i, tightShiftedPolynomial jointTheory
        (a i) (S.degree i) (inverseY s) (y i)) / markedF jointTheory g 0 s)) /
          (2 * Real.pi ^ 2) ^ k := by
      apply sum_le_sum
      intro a hav
      rw [TightTransfer.ratio S x (fun i => hbox.1 i) a hp (ha a hav).1 hg2 (ha a hav).2.2 n,
        ← cutProductG_ofReal jointTheory a S.degree y s ⟨hx.1.le, hx.2⟩]
      exact div_le_div_of_nonneg_right (hT.2 _ _ _ hp (ha a hav).1 (ha a hav).2.1 y) hP.le
    _ = (K / (2 * Real.pi ^ 2) ^ k) * ((∑ a ∈ genera A S t,
        ∏ i, tightShiftedPolynomial jointTheory (a i) (S.degree i) (inverseY s) (y i)) /
          markedF jointTheory g 0 s) := by
      rw [← sum_div, ← mul_sum, ← sum_div]
      ring
    _ ≤ (K / (2 * Real.pi ^ 2) ^ k) * (C * r (inverseY s) ^ k / (g : ℝ) ^ (Q - 1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = K * C * (r (inverseY s) ^ k / (2 * Real.pi ^ 2) ^ k) / (g : ℝ) ^ (Q - 1) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hK.2 hC.le) hscale
        (by positivity) (by positivity)) (by positivity)

lemma group_cut (t : Finset (A.Orbit g n k)) (K : SkeletonCatalogue k)
    (ht : ∀ o ∈ t, Eligible A o) (hk : ∀ o ∈ t, key A o = K) (x : Fin k → ℝ) :
    ∃ s : Finset (Orbits A K.2 (g := g) (n := n)), (∀ o ∈ s, Eligible A o.val) ∧
      ∑ o ∈ t, childMass (A.cut o) x = ∑ o ∈ s, childMass (A.cut o.val) x := by
  classical
  let e : {o // o ∈ t} → Orbits A K.2 (g := g) (n := n) := fun o =>
    ⟨o.val, by
      have h := key_realizes A o.val
      rw [hk o.val o.property] at h
      exact h⟩
  have he : Function.Injective e := by
    intro a b h
    have heq := congrArg Subtype.val h
    exact Subtype.ext heq
  refine ⟨t.attach.image e, ?_, ?_⟩
  · intro p hp
    obtain ⟨o, _, rfl⟩ := mem_image.mp hp
    exact ht o.val o.property
  · rw [sum_image (fun _ _ _ _ h => he h)]
    exact (sum_attach t (fun o => childMass (A.cut o) x)).symm

theorem all (k : ℕ) (hk : 1 ≤ k) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      ∀ x ∈ cutLengthBox k (L / tightScale ((n : ℝ) / (g : ℝ))),
      (∑ o ∈ RawCuts.selected A g n k, childMass (A.cut o) x) / volumeModel jointTheory g n ≤
        C * tightScale ((n : ℝ) / (g : ℝ)) ^ (2 * k) / (g : ℝ) := by
  classical
  obtain ⟨C, hC, N, h⟩ := fixed A k hk L
  let M := Fintype.card (SkeletonCatalogue k) + 1
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  refine ⟨M * C, by positivity, max N 2, ?_⟩
  intro g hg n x hx
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hg0 : 0 < (g : ℝ) := zero_lt_one.trans_le hg1
  let d := tightScale ((n : ℝ) / (g : ℝ))
  have hd : 0 < d := tightScale_pos _ (by positivity)
  have hK (K : SkeletonCatalogue k) :
      (∑ o ∈ RawCuts.selected A g n k with key A o = K,
        childMass (A.cut o) x) / volumeModel jointTheory g n ≤
          C * d ^ (2 * k) / (g : ℝ) := by
    let t := (RawCuts.selected A g n k).filter fun o => key A o = K
    by_cases he : t = ∅
    · change (∑ o ∈ t, childMass (A.cut o) x) / _ ≤ _
      rw [he, sum_empty, zero_div]
      positivity
    have ht : ∀ o ∈ t, Eligible A o := fun o ho => (mem_selected A o).mp (mem_filter.mp ho).1
    have hkey : ∀ o ∈ t, key A o = K := fun _ ho => (mem_filter.mp ho).2
    obtain ⟨o, ho⟩ := nonempty_iff_ne_empty.mpr he
    have hQ : 2 ≤ K.1.val := by rw [← hkey o ho]; exact (ht o ho).1
    obtain ⟨s, hs, hm⟩ := group_cut A t K ht hkey x
    change (∑ o ∈ t, childMass (A.cut o) x) / _ ≤ _
    rw [hm]
    exact (h g (by omega) n _ K.2 s hs x hx).trans
      (div_le_div_of_nonneg_left (by positivity) hg0 (le_self_pow₀ hg1 (by omega)))
  rw [← sum_fiberwise (RawCuts.selected A g n k) (key A) (fun o => childMass (A.cut o) x), sum_div]
  refine (sum_le_sum (s := univ) (fun K _ => hK K)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.le_succ (Fintype.card (SkeletonCatalogue k)))) hC.le)
    (pow_nonneg hd.le _)) hg0.le

end WP.V5.GenuineChildCut.TightRawBound
end
