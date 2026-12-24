import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteMatrixReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowChainMatch

/-! A cyclic change of contour coordinates acts on the actual chain
metric once the primitive tree identifications and label costs match. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- Two maps preserving the elementary chain steps give the same
chain distance when their composite differs by tree identifications. -/
theorem chainEDistance_eq_of_inverse_tree {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    {c : A → A → ℝ≥0∞} {d : B → B → ℝ≥0∞} (f : A → B) (g : B → A)
    (hf : ∀ x y, R x y → S (f x) (f y)) (hg : ∀ u v, S u v → R (g u) (g v))
    (hCost : ∀ x y, d (f x) (f y) ≤ c x y) (hBackCost : ∀ u v, c (g u) (g v) ≤ d u v)
    (hBack : ∀ x, R x (g (f x))) (x y : A) :
    chainEDistance R c x y = chainEDistance S d (f x) (f y) := by
  apply le_antisymm _ (chainEDistance_le_of_mapping f hf hCost x y)
  calc
    chainEDistance R c x y ≤ chainEDistance R c (g (f x)) (g (f y)) := by
      let _ : PseudoEMetricSpace A := codePremetric R c
      change edist x y ≤ edist (g (f x)) (g (f y))
      have hx : edist x (g (f x)) = 0 := chainEDistance_zero_of_tree_same R c (hBack x)
      have hy : edist (g (f y)) y = 0 := by
        rw [edist_comm]
        exact chainEDistance_zero_of_tree_same R c (hBack y)
      simpa only [hx, hy, zero_add, add_zero] using edist_triangle4 x (g (f x)) (g (f y)) y
    _ ≤ chainEDistance S d (f x) (f y) := chainEDistance_le_of_mapping g hg hBackCost _ _

open Set in
private theorem infimum_subtract_label {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (z : ℝ → ℝ) (hz : Continuous z) (a : ℝ) :
    sInf ((fun t => z t - a) '' K) = sInf (z '' K) - a := by
  have hShift : Continuous (fun t => z t - a) := hz.sub continuous_const
  apply le_antisymm
  · apply (le_sub_iff_add_le).mpr
    refine le_csInf (hne.image z) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h := csInf_le (hK.image hShift).bddBelow (mem_image_of_mem (fun t => z t - a) ht)
    linarith
  · refine le_csInf (hne.image (fun t => z t - a)) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact sub_le_sub_right (csInf_le (hK.image hz).bddBelow (mem_image_of_mem z ht)) a

open Set in
/-- Recentring the actual contour labels at a different root preserves the
primitive cost computed from the two original contour arcs. -/
theorem circleLabelCost_subtract_root (T : ℝ) (z : ℝ → ℝ) (hz : Continuous z) (a : ℝ)
    (s t : Icc 0 T) : circleLabelCost T (fun u => z u - a) s t = circleLabelCost T z s t := by
  let X := uIcc (s : ℝ) t
  let Y := Icc 0 (min (s : ℝ) t) ∪ Icc (max (s : ℝ) t) T
  have hX : IsCompact X := isCompact_uIcc
  have hY : IsCompact Y := isCompact_Icc.union isCompact_Icc
  have hXs : X.Nonempty := ⟨s, left_mem_uIcc⟩
  have hYs : Y.Nonempty := ⟨0, Or.inl ⟨le_rfl, le_min s.property.1 t.property.1⟩⟩
  change (z s - a) + (z t - a) - 2 * max (sInf ((fun u => z u - a) '' X))
      (sInf ((fun u => z u - a) '' Y)) = z s + z t - 2 * max (sInf (z '' X)) (sInf (z '' Y))
  rw [infimum_subtract_label hX hXs z hz a, infimum_subtract_label hY hYs z hz a, max_sub_sub_right]
  ring

open Set in
/-- A rooted nonnegative contour identifies its original two endpoint times
in the actual lifetime tree relation. -/
theorem finiteTreeSame_zero_one_of_nonneg (e : ℝ → ℝ)
    (h0 : e 0 = 0) (h1 : e 1 = 0) (h : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x) :
    finiteTreeSame 1 e 0 1 := by
  have hBound : BddBelow (e '' Icc (0 : ℝ) 1) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht⟩
  have hZero : (0 : ℝ) ∈ e '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hInf : sInf (e '' Icc (0 : ℝ) 1) = 0 := by
    refine le_antisymm (csInf_le hBound hZero) (le_csInf ⟨0, hZero⟩ ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  unfold finiteTreeSame finiteLifetimeCovariance
  change e 0 + e 1 - 2 * sInf (e '' uIcc (0 : ℝ) 1) = 0
  rw [uIcc_of_le zero_le_one, h0, h1, hInf]
  ring

end WP.V5.Brownian.TangentCoding

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- The inverse cyclic shift is represented on the original closed unit interval. -/
def finiteContourRotationComplement (r : I) : I :=
  ⟨1 - (r : ℝ), sub_nonneg.mpr r.property.2, sub_le_self _ r.property.1⟩

private theorem coe_finiteContourRotate (r t : I) :
    (finiteContourRotate r t : ℝ) =
      if (r : ℝ) + t ≤ 1 then (r : ℝ) + t else (r : ℝ) + t - 1 := rfl

/-- Returning through the inverse cyclic coordinate change fixes every
contour time, with time zero represented by the same terminal endpoint. -/
theorem finiteContourRotate_complement (r t : I) :
    finiteContourRotate (finiteContourRotationComplement r) (finiteContourRotate r t) =
      if t = 0 then 1 else t := by
  let a := finiteContourRotationComplement r
  change finiteContourRotate a (finiteContourRotate r t) = if t = 0 then 1 else t
  have ha : (a : ℝ) = 1 - (r : ℝ) := rfl
  by_cases ht : t = 0
  · subst t
    rw [ite_eq_left rfl, finiteContourRotate_zero]
    apply Subtype.ext
    change (finiteContourRotate a r : ℝ) = 1
    have hs : (a : ℝ) + (r : ℝ) = 1 := by
      rw [ha]
      ring
    exact ((coe_finiteContourRotate a r).trans (ite_eq_left hs.le)).trans hs
  · rw [ite_eq_right ht]
    apply Subtype.ext
    let b := finiteContourRotate r t
    change (finiteContourRotate a b : ℝ) = (t : ℝ)
    have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 fun h => ht (Subtype.ext h.symm)
    by_cases hfirst : (r : ℝ) + t ≤ 1
    · have hb : (b : ℝ) = (r : ℝ) + t :=
        (coe_finiteContourRotate r t).trans (ite_eq_left hfirst)
      have hs : (a : ℝ) + (b : ℝ) = 1 + (t : ℝ) := by
        rw [ha, hb]
        ring
      have hOuter : ¬ (a : ℝ) + (b : ℝ) ≤ 1 := by
        rw [hs]
        linarith
      calc
        _ = (a : ℝ) + (b : ℝ) - 1 := (coe_finiteContourRotate a b).trans (ite_eq_right hOuter)
        _ = _ := by
          rw [hs]
          ring
    · have hb : (b : ℝ) = (r : ℝ) + t - 1 :=
        (coe_finiteContourRotate r t).trans (ite_eq_right hfirst)
      have hs : (a : ℝ) + (b : ℝ) = (t : ℝ) := by
        rw [ha, hb]
        ring
      have hOuter : (a : ℝ) + (b : ℝ) ≤ 1 := hs.le.trans t.property.2
      exact ((coe_finiteContourRotate a b).trans (ite_eq_left hOuter)).trans hs

private theorem finiteTreeSame_self (e : ℝ → ℝ) (t : I) : finiteTreeSame 1 e t t := by
  unfold finiteTreeSame finiteLifetimeCovariance
  change e t + e t - 2 * sInf (e '' (Set.uIcc (t : ℝ) t)) = 0
  rw [Set.uIcc_self, Set.image_singleton, csInf_singleton]
  ring

/-- The original compact contour chain metric transports under a cyclic
rotation that preserves the two primitive reads in both directions. -/
theorem finiteContourChainEDistance_rotate (r : I) (e z E Z : ℝ → ℝ)
    (hEndpoints : finiteTreeSame 1 E 0 1)
    (hTree : ∀ s t : I, finiteTreeSame 1 E s t →
      finiteTreeSame 1 e (finiteContourRotate r s) (finiteContourRotate r t))
    (hTreeBack : ∀ s t : I, finiteTreeSame 1 e s t →
      finiteTreeSame 1 E (finiteContourRotate (finiteContourRotationComplement r) s)
        (finiteContourRotate (finiteContourRotationComplement r) t))
    (hCost : ∀ s t : I, finiteCost 1 z (finiteContourRotate r s) (finiteContourRotate r t) ≤
      finiteCost 1 Z s t)
    (hCostBack : ∀ s t : I,
      finiteCost 1 Z (finiteContourRotate (finiteContourRotationComplement r) s)
        (finiteContourRotate (finiteContourRotationComplement r) t) ≤ finiteCost 1 z s t)
    (s t : I) : chainEDistance (finiteTreeSame 1 E) (finiteCost 1 Z) s t =
      chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z)
        (finiteContourRotate r s) (finiteContourRotate r t) := by
  refine chainEDistance_eq_of_inverse_tree (finiteContourRotate r)
    (finiteContourRotate (finiteContourRotationComplement r)) hTree hTreeBack hCost hCostBack ?_ s t
  intro a
  rw [finiteContourRotate_complement]
  by_cases h : a = 0
  · subst a
    rw [ite_eq_left rfl]
    exact hEndpoints
  · rw [ite_eq_right h]
    exact finiteTreeSame_self E a

end WP.V5.Brownian.MeasuredReroot
