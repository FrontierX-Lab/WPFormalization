import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.Chain
import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! Curien–Le Gall's two deterministic quotient formulas, before selecting
the stochastic excursion and Gaussian label laws. The compact case uses the
two arcs of the excursion circle. The two-sided case uses exterior tails
for the lifetime covariance across zero and the intervening interval for the
label cost, exactly as specified in the introduction and Section 2.2. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

open Set Metric MeasureTheory WP.V5.MeasuredGeometry

private def infOn (z : ℝ → ℝ) (K : Set ℝ) : ℝ := sInf (z '' K)

private theorem infOn_le_at (z : ℝ → ℝ) (hz : Continuous z) {K : Set ℝ}
    (hK : IsCompact K) {x : ℝ} (hx : x ∈ K) : infOn z K ≤ z x :=
  csInf_le (hK.image hz).bddBelow ⟨x,hx,rfl⟩

/-- The interval cost uses the inner arc in the plane, and bounds the
minimum of the two possible label costs in the finite coding. -/
def intervalLabelCost (z : ℝ → ℝ) (s t : ℝ) : ℝ :=
  z s + z t - 2 * infOn z (uIcc s t)

theorem intervalLabelCost_nonneg (z : ℝ → ℝ) (hz : Continuous z) (s t : ℝ) :
    0 ≤ intervalLabelCost z s t := by
  have hs := infOn_le_at z hz isCompact_uIcc (left_mem_uIcc (a:=s) (b:=t))
  have ht := infOn_le_at z hz isCompact_uIcc (right_mem_uIcc (a:=s) (b:=t))
  unfold intervalLabelCost
  linarith only [hs,ht]

private theorem intervalLabelCost_near (z : ℝ → ℝ) (hz : Continuous z) (x ε : ℝ) (hε : 0<ε) :
    ∃ δ > 0, ∀ y, dist y x < δ → intervalLabelCost z y x < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp hz x (ε/4) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hY := (abs_lt.mp (by simpa only [Real.dist_eq] using h y hy)).2
  have hLo : z x-ε/4 ≤ infOn z (uIcc y x) := by
    refine le_csInf ((show (uIcc y x).Nonempty from ⟨x,right_mem_uIcc⟩).image _) ?_
    rintro _ ⟨w,hw,rfl⟩
    have hdist : dist w x ≤ dist y x := by
      rw [Real.dist_eq,Real.dist_eq,abs_le]
      by_cases hxy : x ≤ y
      · rw [uIcc_of_ge hxy] at hw
        rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        constructor <;> linarith only [hw.1,hw.2,hxy]
      · have hyx := le_of_not_ge hxy
        rw [uIcc_of_le hyx] at hw
        rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
        constructor <;> linarith only [hw.1,hw.2,hyx]
    have hw' := (abs_lt.mp (by simpa only [Real.dist_eq] using h w (hdist.trans_lt hy))).1
    linarith only [hw']
  unfold intervalLabelCost
  linarith only [hY,hLo,hε]

/-- Finite lifetime covariance is the minimum along the inner arc. -/
def finiteLifetimeCovariance (e : ℝ → ℝ) (s t : ℝ) : ℝ := infOn e (uIcc s t)

/-- The two-sided lifetime interval is exterior only across zero. -/
def planeLifetimeInterval (s t : ℝ) : Set ℝ :=
  if 0 ≤ s*t then uIcc s t else Iic (min s t) ∪ Ici (max s t)

def planeLifetimeCovariance (X : ℝ → ℝ) (s t : ℝ) : ℝ := infOn X (planeLifetimeInterval s t)

/-- The underlying lifetime-tree identifications used by the two label
chain metrics. -/
def finiteTreeSame (T : ℝ) (e : ℝ → ℝ) (s t : Icc 0 T) : Prop :=
  e s + e t - 2 * finiteLifetimeCovariance e s t = 0

def planeTreeSame (X : ℝ → ℝ) (s t : ℝ) : Prop :=
  X s + X t - 2 * planeLifetimeCovariance X s t = 0

/-- The original finite duration label cost from the better of the two
cyclic arcs. -/
def circleLabelCost (T : ℝ) (z : ℝ → ℝ) (s t : Icc 0 T) : ℝ :=
  z s + z t - 2 * max (infOn z (uIcc (s:ℝ) t))
    (infOn z (Icc 0 (min (s:ℝ) t) ∪ Icc (max (s:ℝ) t) T))

theorem circleLabelCost_nonneg (T : ℝ) (z : ℝ → ℝ) (hz : Continuous z) (s t : Icc 0 T) :
    0 ≤ circleLabelCost T z s t := by
  have hA := isCompact_Icc (a:=(0:ℝ)) (b:=min (s:ℝ) t)
  have hB := isCompact_Icc (a:=max (s:ℝ) t) (b:=T)
  have hs : (s:ℝ) ∈ Icc 0 (min (s:ℝ) t) ∪ Icc (max (s:ℝ) t) T := by
    rcases le_total (s:ℝ) t with h | h
    · exact Or.inl ⟨s.property.1,le_min le_rfl h⟩
    · exact Or.inr ⟨max_le le_rfl h,s.property.2⟩
  have ht : (t:ℝ) ∈ Icc 0 (min (s:ℝ) t) ∪ Icc (max (s:ℝ) t) T := by
    rcases le_total (s:ℝ) t with h | h
    · exact Or.inr ⟨max_le h le_rfl,t.property.2⟩
    · exact Or.inl ⟨t.property.1,le_min h le_rfl⟩
  have hMs := max_le (infOn_le_at z hz isCompact_uIcc (left_mem_uIcc (a:=(s:ℝ)) (b:=(t:ℝ))))
    (infOn_le_at z hz (hA.union hB) hs)
  have hMt := max_le (infOn_le_at z hz isCompact_uIcc (right_mem_uIcc (a:=(s:ℝ)) (b:=(t:ℝ))))
    (infOn_le_at z hz (hA.union hB) ht)
  unfold circleLabelCost
  linarith only [hMs,hMt]

theorem circleLabelCost_le_interval (T : ℝ) (z : ℝ → ℝ) (s t : Icc 0 T) :
    circleLabelCost T z s t ≤ intervalLabelCost z s t := by
  unfold circleLabelCost intervalLabelCost
  linarith only [le_max_left (infOn z (uIcc (s:ℝ) t))
    (infOn z (Icc 0 (min (s:ℝ) t) ∪ Icc (max (s:ℝ) t) T))]

def finiteCost (T : ℝ) (z : ℝ → ℝ) (s t : Icc 0 T) : ℝ≥0∞ :=
  ENNReal.ofReal (circleLabelCost T z s t)

def planeCost (z : ℝ → ℝ) (s t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (intervalLabelCost z s t)

abbrev FiniteCodeSpace (T : ℝ) (e z : ℝ → ℝ) :=
  CodeQuotient (finiteTreeSame T e) (finiteCost T z) (fun _ _ => ENNReal.ofReal_ne_top)

abbrev PlaneCodeSpace (X z : ℝ → ℝ) :=
  CodeQuotient (planeTreeSame X) (planeCost z) (fun _ _ => ENNReal.ofReal_ne_top)

def finiteCodeProjection (T : ℝ) (e z : ℝ → ℝ) : Icc 0 T → FiniteCodeSpace T e z :=
  codeProjection (finiteTreeSame T e) (finiteCost T z) (fun _ _ => ENNReal.ofReal_ne_top)

def planeCodeProjection (X z : ℝ → ℝ) : ℝ → PlaneCodeSpace X z :=
  codeProjection (planeTreeSame X) (planeCost z) (fun _ _ => ENNReal.ofReal_ne_top)

theorem finiteCodeProjection_surjective (T : ℝ) (e z : ℝ → ℝ) :
    Function.Surjective (finiteCodeProjection T e z) :=
  codeProjection_surjective (finiteTreeSame T e) (finiteCost T z) _

theorem planeCodeProjection_surjective (X z : ℝ → ℝ) :
    Function.Surjective (planeCodeProjection X z) :=
  codeProjection_surjective (planeTreeSame X) (planeCost z) _

theorem continuous_finiteCodeProjection (T : ℝ) (e z : ℝ → ℝ) (hz : Continuous z) :
    Continuous (finiteCodeProjection T e z) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨δ,hδ,h⟩ := intervalLabelCost_near z hz t ε hε
  refine ⟨δ,hδ,?_⟩
  intro s hs
  have hd := codeProjection_dist_le (finiteTreeSame T e) (finiteCost T z)
    (fun _ _ => ENNReal.ofReal_ne_top) s t
  change dist (finiteCodeProjection T e z s) (finiteCodeProjection T e z t) ≤
    (ENNReal.ofReal (circleLabelCost T z s t)).toReal at hd
  rw [ENNReal.toReal_ofReal (circleLabelCost_nonneg T z hz s t)] at hd
  exact (hd.trans (circleLabelCost_le_interval T z s t)).trans_lt (h s hs)

theorem continuous_planeCodeProjection (X z : ℝ → ℝ) (hz : Continuous z) :
    Continuous (planeCodeProjection X z) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨δ,hδ,h⟩ := intervalLabelCost_near z hz t ε hε
  refine ⟨δ,hδ,?_⟩
  intro s hs
  have hd := codeProjection_dist_le (planeTreeSame X) (planeCost z)
    (fun _ _ => ENNReal.ofReal_ne_top) s t
  change dist (planeCodeProjection X z s) (planeCodeProjection X z t) ≤
    (ENNReal.ofReal (intervalLabelCost z s t)).toReal at hd
  rw [ENNReal.toReal_ofReal (intervalLabelCost_nonneg z hz s t)] at hd
  exact hd.trans_lt (h s hs)

/-- Only a null-irrelevant extension of finite contour times outside the
physical interval. The extension fixes each time in the interval. -/
def clampedFiniteTime (T : ℝ) (hT : 0≤T) (t : ℝ) : Icc 0 T :=
  ⟨max 0 (min t T),le_max_left _ _,max_le hT (min_le_right _ _)⟩

theorem clampedFiniteTime_mem (T : ℝ) (hT : 0≤T) (t : Icc 0 T) :
    clampedFiniteTime T hT t = t := by
  apply Subtype.ext
  change max 0 (min (t:ℝ) T) = t
  rw [min_eq_left t.property.2,max_eq_right t.property.1]

def realFiniteCodeProjection (T : ℝ) (hT : 0≤T) (e z : ℝ → ℝ) (t : ℝ) : FiniteCodeSpace T e z :=
  finiteCodeProjection T e z (clampedFiniteTime T hT t)

theorem continuous_realFiniteCodeProjection (T : ℝ) (hT : 0≤T) (e z : ℝ → ℝ) (hz : Continuous z) :
    Continuous (realFiniteCodeProjection T hT e z) :=
  (continuous_finiteCodeProjection T e z hz).comp
    ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk
       (fun t => (clampedFiniteTime T hT t).property))

end WP.V5.Brownian.TangentCoding
