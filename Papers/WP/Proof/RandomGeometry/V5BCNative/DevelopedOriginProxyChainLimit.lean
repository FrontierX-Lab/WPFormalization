import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

/-! Equations (70) and the actual contour identifications imply the
chain bound (71) and the rooted comparison in BC Proposition 43. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set
open scoped ENNReal

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.TangentCoding

/-- The original covariance definition of CRT identification has the
same endpoint-minimum meaning as the normalized height comparison. -/
theorem finiteTreeSame_iff_endpoint_minimum (T : ℝ) (e : ℝ → ℝ)
    (he : Continuous e) (s t : Icc (0:ℝ) T) :
    finiteTreeSame T e s t ↔ e s = e t ∧ ∀ u ∈ uIcc (s:ℝ) t, e s ≤ e u := by
  let m := sInf (e '' uIcc (s:ℝ) t)
  have hBelow : BddBelow (e '' uIcc (s:ℝ) t) := (isCompact_uIcc.image he).bddBelow
  have hs : m ≤ e s := csInf_le hBelow ⟨s,left_mem_uIcc,rfl⟩
  have ht : m ≤ e t := csInf_le hBelow ⟨t,right_mem_uIcc,rfl⟩
  change e s+e t-2*m = 0 ↔ _
  constructor
  · intro h
    have hEq : e s = m := by linarith only [h,hs,ht]
    refine ⟨by linarith only [h,hEq],fun u hu => ?_⟩
    rw [hEq]
    exact csInf_le hBelow ⟨u,hu,rfl⟩
  · rintro ⟨hEq,hMin⟩
    have h : e s ≤ m := le_csInf ⟨e s,⟨s,left_mem_uIcc,rfl⟩⟩ (by
      rintro _ ⟨u,hu,rfl⟩
      exact hMin u hu)
    linarith only [hEq,h,hs]

/-- Both cyclic arcs contain the root time. At a global label minimum
their infima coincide with its label. -/
theorem original_circleLabelCost_at_global_minimum (T : ℝ) (z : ℝ → ℝ)
    (hz : Continuous z) (a s : Icc (0:ℝ) T) (ha : ∀ u ∈ Icc (0:ℝ) T, z a ≤ z u) :
    circleLabelCost T z a s = z s-z a := by
  let A := uIcc (a:ℝ) s
  let B := Icc 0 (min (a:ℝ) s) ∪ Icc (max (a:ℝ) s) T
  have hA : (a:ℝ) ∈ A := left_mem_uIcc
  have hB : (a:ℝ) ∈ B := by
    rcases le_total (a:ℝ) s with h | h
    · exact Or.inl ⟨a.property.1,le_min le_rfl h⟩
    · exact Or.inr ⟨max_le le_rfl h,a.property.2⟩
  have hA' : A ⊆ Icc 0 T := fun _ h => ⟨(le_min a.property.1 s.property.1).trans h.1,
    h.2.trans (max_le a.property.2 s.property.2)⟩
  have hB' : B ⊆ Icc 0 T := by
    rintro u (hu | hu)
    · exact ⟨hu.1,hu.2.trans ((min_le_left _ _).trans a.property.2)⟩
    · exact ⟨(a.property.1.trans (le_max_left _ _)).trans hu.1,hu.2⟩
  have hInf (C : Set ℝ) (hC : IsCompact C) (haC : (a:ℝ) ∈ C) (hSub : C ⊆ Icc 0 T) :
      sInf (z '' C) = z a := by
    apply le_antisymm (csInf_le (hC.image hz).bddBelow ⟨a,haC,rfl⟩)
    refine le_csInf (show (z '' C).Nonempty from ⟨z a,⟨a,haC,rfl⟩⟩) ?_
    rintro _ ⟨u,hu,rfl⟩
    exact ha u (hSub hu)
  change z a+z s-2*max (sInf (z '' A)) (sInf (z '' B)) = _
  rw [hInf A isCompact_uIcc hA hA',hInf B (isCompact_Icc.union isCompact_Icc) hB hB',max_self]
  ring

/-- The scaled chain distance is maximal among real pseudometrics that
respect the original CRT pairs and the original circular label upper
bound. This is equation (71) with its scale. -/
theorem original_proxy_le_scaled_finite_chainEDistance (T a : ℝ) (ha : 0 < a)
    (e z : ℝ → ℝ) (D : Icc (0:ℝ) T → Icc (0:ℝ) T → ℝ)
    (hNonneg : ∀ s t, 0 ≤ D s t) (hSelf : ∀ s, D s s = 0)
    (hSymm : ∀ s t, D s t = D t s)
    (hTriangle : ∀ s t u, D s u ≤ D s t+D t u)
    (hIdent : ∀ s t, finiteTreeSame T e s t → D s t = 0)
    (hUpper : ∀ s t, D s t ≤ a*circleLabelCost T z s t) (s t : Icc (0:ℝ) T) :
    D s t ≤ a*(chainEDistance (finiteTreeSame T e) (finiteCost T z) s t).toReal := by
  let A := ENNReal.ofReal a
  have hA₀ : A ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hAT : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hBound {x y : Icc (0:ℝ) T} {r : ℝ≥0∞}
      (h : CodeChain (finiteTreeSame T e) (finiteCost T z) x y r) : ENNReal.ofReal (D x y) ≤ A*r := by
    induction h with
    | nil x => simp [hSelf]
    | sameTreePoint h => simp [hIdent _ _ h]
    | labelLeg x y =>
        rw [finiteCost,←ENNReal.ofReal_mul ha.le]
        exact ENNReal.ofReal_le_ofReal (hUpper x y)
    | concat _ _ h₁ h₂ =>
        rw [mul_add]
        exact (ENNReal.ofReal_le_ofReal (hTriangle _ _ _)).trans
          (ENNReal.ofReal_add_le.trans (add_le_add h₁ h₂))
    | reverse _ h => simpa only [hSymm] using h
  have hDom : ENNReal.ofReal (D s t) ≤ A*chainEDistance (finiteTreeSame T e) (finiteCost T z) s t := by
    rw [chainEDistance,ENNReal.mul_iInf_of_ne hA₀ hAT]
    refine le_iInf fun r => ?_
    rw [ENNReal.mul_iInf_of_ne hA₀ hAT]
    exact le_iInf fun h => hBound h
  have hC : chainEDistance (finiteTreeSame T e) (finiteCost T z) s t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (chainEDistance_le_labelCost _ _ s t)
  have hFin : A*chainEDistance (finiteTreeSame T e) (finiteCost T z) s t ≠ ∞ :=
    ENNReal.mul_ne_top hAT hC
  simpa only [ENNReal.toReal_ofReal (hNonneg s t),ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,A]
    using ENNReal.toReal_mono hFin hDom

/-- The rooted part of Proposition 43 follows by the two bounds in
(70), the exact chain bound (71), and the global label minimum. -/
theorem original_proxy_and_finite_chain_at_label_minimum (T a : ℝ) (ha : 0 < a)
    (e z : ℝ → ℝ) (hz : Continuous z)
    (D : Icc (0:ℝ) T → Icc (0:ℝ) T → ℝ)
    (hLower : ∀ s t : Icc (0:ℝ) T, a*|z s-z t| ≤ D s t)
    (hUpper : ∀ s t, D s t ≤ a*circleLabelCost T z s t)
    (hChain : ∀ s t, D s t ≤ a*(chainEDistance (finiteTreeSame T e) (finiteCost T z) s t).toReal)
    (m s : Icc (0:ℝ) T) (hm : ∀ u ∈ Icc (0:ℝ) T, z m ≤ z u) :
    D m s = a*(z s-z m) ∧
      a*(chainEDistance (finiteTreeSame T e) (finiteCost T z) m s).toReal = a*(z s-z m) := by
  have hGap := sub_nonneg.mpr (hm s s.property)
  have hl := hLower m s
  rw [abs_sub_comm,abs_of_nonneg hGap] at hl
  have hu := hUpper m s
  rw [original_circleLabelCost_at_global_minimum T z hz m s hm] at hu
  refine ⟨le_antisymm hu hl,le_antisymm ?_ (hl.trans (hChain m s))⟩
  apply mul_le_mul_of_nonneg_left _ ha.le
  have h := codeProjection_dist_le (finiteTreeSame T e) (finiteCost T z)
    (fun _ _ => ENNReal.ofReal_ne_top) m s
  change (chainEDistance (finiteTreeSame T e) (finiteCost T z) m s).toReal ≤
    (ENNReal.ofReal (circleLabelCost T z m s)).toReal at h
  rw [ENNReal.toReal_ofReal (circleLabelCost_nonneg T z hz m s)] at h
  rwa [original_circleLabelCost_at_global_minimum T z hz m s hm] at h

end WP.V5.Brownian.BC
