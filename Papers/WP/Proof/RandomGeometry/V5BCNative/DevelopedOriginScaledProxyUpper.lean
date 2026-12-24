import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourEdgeLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

/-! The continuous limit label approximation implies the original finite
scaled upper bound (67) at every pair of exact physical leaf visits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
open Set
open scoped unitInterval MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling
open WP.V5.Brownian.TangentCoding

/-- Apply real label approximation on the actual finite contour to the
cross-horocycle proxy on its exact grid. Each intermediate edge is
compared at its own midpoint. The two endpoint labels are read from the
same continuous comparison path at the exact leaf visits. -/
theorem actual_finite_proxy_grid_scaled_upper_of_label_approximation
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (x : ℕ → ℝ) (hx : StrictMono x) (h₀ : x 0 = 0)
    (Z : ℝ → ℝ) (hZ : Continuous Z) (δ : ℝ)
    (i j : Fin (t.val.1.numLeaves+1))
    (hij : actualOppositeContourLeafTimes t.val.1.numLeaves t i < actualOppositeContourLeafTimes t.val.1.numLeaves t j) :
    let D := (finiteContourOppositeVisits t.val).length
    let N := t.val.1.numLeaves
    let R := F.realize t
    let s := ((N+1:ℕ):ℝ)^(-(1/4:ℝ))
    let u := actualOppositeContourLeafTimes N t i
    let v := actualOppositeContourLeafTimes N t j
    x D = 1 →
    ∀ (_rows : (k : Fin D) → FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val k.val)
      (x k.val) (x (k.val+1))),
      (∀ w : I, |s * actualOppositeContourLabelValue t w - Z w| ≤ δ) →
      s * actualFiniteContourProxyDistance F N t (actualFiniteContourLeafTimes N t i)
        (actualFiniteContourLeafTimes N t j) ≤
        circleLabelCost 1 Z u v/2+2*δ+s*(2*Real.log (N:ℝ)+10) := by
  intro D N R s u v hD rows hApprox
  let l := actualFiniteContourLeafLabel t i
  let r := actualFiniteContourLeafLabel t j
  let d := actualFiniteContourProxyDistance F N t (actualFiniteContourLeafTimes N t i)
    (actualFiniteContourLeafTimes N t j)
  let K := 2*Real.log (N:ℝ)+10
  let A := Icc (u:ℝ) (v:ℝ)
  let B := Icc 0 (u:ℝ) ∪ Icc (v:ℝ) 1
  let e := sInf (Z '' A)
  let f := sInf (Z '' B)
  have hs : 0 < s := by dsimp only [s]; positivity
  have huv : (u:ℝ) ≤ (v:ℝ) := hij.le
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
  let m := (e-δ)/s
  let m' := (f-δ)/s
  have hLabel {J : Set ℝ} (hJ : IsCompact J) (w : I) (hw : (w:ℝ) ∈ J) :
      (sInf (Z '' J)-δ)/s ≤ actualOppositeContourLabelValue t w := by
    apply (div_le_iff₀ hs).mpr
    have hMin := csInf_le (hJ.image hZ).bddBelow ⟨w,hw,rfl⟩
    have hLow := (abs_le.mp (hApprox w)).1
    linarith only [hMin,hLow]
  have huA : (u:ℝ) ∈ A := ⟨le_rfl,huv⟩
  have hvA : (v:ℝ) ∈ A := ⟨huv,le_rfl⟩
  have huB : (u:ℝ) ∈ B := Or.inl ⟨u.property.1,le_rfl⟩
  have hvB : (v:ℝ) ∈ B := Or.inr ⟨le_rfl,v.property.2⟩
  have hB : IsCompact B := isCompact_Icc.union isCompact_Icc
  have hu : actualOppositeContourLabelValue t u = l := actualOppositeContourLabelValue_at_leaf t i
  have hv : actualOppositeContourLabelValue t v = r := actualOppositeContourLabelValue_at_leaf t j
  have hmu : m ≤ l := hu ▸ hLabel isCompact_Icc u huA
  have hmv : m ≤ r := hv ▸ hLabel isCompact_Icc v hvA
  have hmu' : m' ≤ l := hu ▸ hLabel hB u huB
  have hmv' : m' ≤ r := hv ▸ hLabel hB v hvB
  obtain ⟨a,b,hab,hb,hTimeA,hTimeB,hPath⟩ := finiteOrigin_actual_proxy_grid_label_upper F t hN x hx h₀ i j hij hD rows
  have hRead (k : Fin D) : actualOppositeContourLabelValue t (actualOppositeContourVisitMidpoint t k) =
      incomingLabel (.inl t.val) (rows k).child :=
    (actualOppositeContourLabelValue_at_midpoint t k).trans (rows k).child_label_eq_edge_label.symm
  have hI (k : Fin D) : ((actualOppositeContourVisitMidpoint t k):ℝ) = ((k.val:ℝ)+1/2)/(D:ℝ) := rfl
  have hMidA (k : Fin D) (hka : a ≤ k.val) (hkb : k.val < b) :
      ((actualOppositeContourVisitMidpoint t k):ℝ) ∈ A := by
    change ((actualOppositeContourVisitMidpoint t k):ℝ) ∈ Icc (u:ℝ) (v:ℝ)
    rw [show (u:ℝ) = (a:ℝ)/(D:ℝ) from hTimeA,show (v:ℝ) = (b:ℝ)/(D:ℝ) from hTimeB,hI]
    have hk₀ : (a:ℝ) ≤ k.val := Nat.cast_le.mpr hka
    have hk₁ : ((k.val:ℝ)+1) ≤ b := by exact_mod_cast Nat.succ_le_of_lt hkb
    exact ⟨(div_le_div_iff_of_pos_right hD').mpr (by linarith only [hk₀]),
      (div_le_div_iff_of_pos_right hD').mpr (by linarith only [hk₁])⟩
  have hMidB (k : Fin D) (hk : b ≤ k.val ∨ k.val < a) :
      ((actualOppositeContourVisitMidpoint t k):ℝ) ∈ B := by
    let w := actualOppositeContourVisitMidpoint t k
    rcases hk with h | h
    · apply Or.inr
      refine ⟨?_,w.property.2⟩
      change (v:ℝ) ≤ (w:ℝ)
      rw [show (v:ℝ) = (b:ℝ)/(D:ℝ) from hTimeB,show (w:ℝ) = _ from hI k]
      have hk : (b:ℝ) ≤ k.val := Nat.cast_le.mpr h
      exact (div_le_div_iff_of_pos_right hD').mpr (by linarith only [hk])
    · apply Or.inl
      refine ⟨w.property.1,?_⟩
      change (w:ℝ) ≤ (u:ℝ)
      rw [show (u:ℝ) = (a:ℝ)/(D:ℝ) from hTimeA,show (w:ℝ) = _ from hI k]
      have hk : ((k.val:ℝ)+1) ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
      exact (div_le_div_iff_of_pos_right hD').mpr (by linarith only [hk])
  have hUpper := hPath m m' hmu hmv hmu' hmv'
    (fun k hka hkb => hRead k ▸ hLabel isCompact_Icc _ (hMidA k hka hkb))
    (fun k hk => hRead k ▸ hLabel hB _ (hMidB k hk))
  have hBounds : d ≤ min ((l+r-2*m)/2) ((l+r-2*m')/2) + K := by
    simpa only [K,add_assoc] using hUpper
  have hApproxU : |s*l-Z u| ≤ δ := by simpa only [hu] using hApprox u
  have hApproxV : |s*r-Z v| ≤ δ := by simpa only [hv] using hApprox v
  have hL := (abs_le.mp hApproxU).2
  have hR := (abs_le.mp hApproxV).2
  have hScale (a : ℝ) : s * ((l+r-2*((a-δ)/s))/2+K) = (s*l+s*r)/2-(a-δ)+s*K := by
    calc
      _ = (s*l+s*r)/2-((a-δ)/s)*s+s*K := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hs.ne']
  have hLeft := mul_le_mul_of_nonneg_left (hBounds.trans
    (add_le_add (min_le_left _ _) le_rfl)) hs.le
  have hRight := mul_le_mul_of_nonneg_left (hBounds.trans
    (add_le_add (min_le_right _ _) le_rfl)) hs.le
  change s*d ≤ s*((l+r-2*((e-δ)/s))/2+K) at hLeft
  change s*d ≤ s*((l+r-2*((f-δ)/s))/2+K) at hRight
  rw [hScale] at hLeft hRight
  have hCircle : circleLabelCost 1 Z u v = Z u + Z v - 2*max e f := by
    unfold circleLabelCost
    rw [uIcc_of_le huv,min_eq_left huv,max_eq_right huv]
    rfl
  change s*d ≤ circleLabelCost 1 Z u v/2+2*δ+s*K
  rw [hCircle]
  rcases le_total e f with h | h
  · rw [max_eq_right h]
    linarith only [hLeft,hRight,hL,hR]
  · rw [max_eq_left h]
    linarith only [hLeft,hRight,hL,hR]

private theorem reflect_real_interval (l r : ℝ) :
    (fun x : ℝ => 1-x) '' Icc (1-r) (1-l) = Icc l r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  · intro hx
    exact ⟨1-x,⟨by linarith only [hx.2],by linarith only [hx.1]⟩,by ring⟩

private theorem reflect_finite_circle_cost (Z : ℝ → ℝ) (u v : I) (h : (v:ℝ) ≤ (u:ℝ)) :
    circleLabelCost 1 (fun r => Z (1-r)) (unitInterval.symm u) (unitInterval.symm v) =
      circleLabelCost 1 Z u v := by
  have hu : ((unitInterval.symm u):ℝ) = 1-(u:ℝ) := rfl
  have hv : ((unitInterval.symm v):ℝ) = 1-(v:ℝ) := rfl
  have hR : (1-(u:ℝ)) ≤ (1-(v:ℝ)) := by linarith only [h]
  have hMap (T : Set ℝ) : (fun r => Z (1-r)) '' T = Z '' ((fun r : ℝ => 1-r) '' T) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨1-x,⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  have hA : (fun r => Z (1-r)) '' Icc (1-(u:ℝ)) (1-(v:ℝ)) = Z '' Icc (v:ℝ) (u:ℝ) := by
    rw [hMap,reflect_real_interval]
  have hLo : (fun x : ℝ => 1-x) '' Icc 0 (1-(u:ℝ)) = Icc (u:ℝ) 1 := by
    simpa only [sub_self] using reflect_real_interval (u:ℝ) 1
  have hHi : (fun x : ℝ => 1-x) '' Icc (1-(v:ℝ)) 1 = Icc 0 (v:ℝ) := by
    simpa only [sub_zero] using reflect_real_interval 0 (v:ℝ)
  have hB : (fun r => Z (1-r)) '' (Icc 0 (1-(u:ℝ)) ∪ Icc (1-(v:ℝ)) 1) =
      Z '' (Icc 0 (v:ℝ) ∪ Icc (u:ℝ) 1) := by
    rw [hMap,image_union,hLo,hHi,union_comm]
  unfold circleLabelCost
  rw [hu,hv,uIcc_of_le hR,uIcc_of_ge h,min_eq_left hR,max_eq_right hR,min_eq_right h,max_eq_left h]
  change Z (1-(1-(u:ℝ))) + Z (1-(1-(v:ℝ))) -
      2 * max (sInf ((fun r => Z (1-r)) '' Icc (1-(u:ℝ)) (1-(v:ℝ))))
        (sInf ((fun r => Z (1-r)) '' (Icc 0 (1-(u:ℝ)) ∪ Icc (1-(v:ℝ)) 1))) = _
  rw [hA,hB,sub_sub_cancel,sub_sub_cancel]
  rfl

/-- The same finite scaled (67) bound in the ordinary left-first paper
clock. The Brownian label approximation uses the exact signed label of
the original edge in this clock and the same leaf-grid proxy. -/
theorem actual_finite_proxy_grid_scaled_upper_of_ordinary_label_approximation
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (x : ℕ → ℝ) (hx : StrictMono x) (h₀ : x 0 = 0)
    (Z : ℝ → ℝ) (hZ : Continuous Z) (δ : ℝ)
    (i j : Fin (t.val.1.numLeaves+1))
    (hij : actualFiniteContourLeafTimes t.val.1.numLeaves t j < actualFiniteContourLeafTimes t.val.1.numLeaves t i) :
    let D := (finiteContourOppositeVisits t.val).length
    let N := t.val.1.numLeaves
    let R := F.realize t
    let s := ((N+1:ℕ):ℝ)^(-(1/4:ℝ))
    let u := actualFiniteContourLeafTimes N t i
    let v := actualFiniteContourLeafTimes N t j
    x D = 1 →
    ∀ (_rows : (k : Fin D) → FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val k.val)
      (x k.val) (x (k.val+1))),
      (∀ w : I, |s * actualOrdinaryContourLabelValue t w - Z w| ≤ δ) →
      s * actualFiniteContourProxyDistance F N t u v ≤
        circleLabelCost 1 Z u v/2+2*δ+s*(2*Real.log (N:ℝ)+10) := by
  intro D N R s u v hD rows hApprox
  have hvu : (v:ℝ) < (u:ℝ) := hij
  have hRev : actualOppositeContourLeafTimes N t i < actualOppositeContourLeafTimes N t j := by
    change 1-(u:ℝ) < 1-(v:ℝ)
    linarith only [hvu]
  let W (r : ℝ) := Z (1-r)
  have hW : Continuous W := hZ.comp (continuous_const.sub continuous_id)
  have hOpp (w : I) : |s*actualOppositeContourLabelValue t w-W w| ≤ δ := by
    have he := hApprox (unitInterval.symm w)
    change |s*actualOppositeContourLabelValue t (unitInterval.symm (unitInterval.symm w))-W w| ≤ δ at he
    rwa [unitInterval.symm_symm] at he
  have he := actual_finite_proxy_grid_scaled_upper_of_label_approximation F t hN x hx h₀ W hW δ i j hRev
    hD rows hOpp
  change s*actualFiniteContourProxyDistance F N t u v ≤
    circleLabelCost 1 W (unitInterval.symm u) (unitInterval.symm v)/2+2*δ+s*(2*Real.log (N:ℝ)+10) at he
  rwa [reflect_finite_circle_cost Z u v hvu.le] at he

end WP.V5.Brownian.BC
