import Papers.WP.Proof.Probability.V5SpineClassical.J1Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The infimum of the literal cadlag function on [0,1]. A cadlag function
need not attain its infimum; no minimum-attainment claim is used here. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.PathMinimum
open WP.Probability WP.Probability.SpineClassicalProposal

def pathInf (x : Path) : ℝ := sInf (Set.range x.val)

lemma path_range_bddBelow (x : Path) : BddBelow (Set.range x.val) := by
  have h := isBounded_image_of_isCadlag_of_isCompact x.cadlag isCompact_univ
  simpa only [Set.image_univ] using h.bddBelow

lemma path_range_nonempty (x : Path) : (Set.range x.val).Nonempty :=
  ⟨x.val ⟨0,by constructor <;> norm_num⟩, Set.mem_range_self _⟩

lemma pathInf_le (x : Path) (t : Time) : pathInf x ≤ x.val t :=
  csInf_le (path_range_bddBelow x) (Set.mem_range_self t)

lemma le_pathInf_iff (x : Path) (a : ℝ) : a ≤ pathInf x ↔ ∀ t, a ≤ x.val t := by
  constructor
  · intro h t; exact h.trans (pathInf_le x t)
  · intro h; exact le_csInf (path_range_nonempty x) (by rintro _ ⟨t,rfl⟩; exact h t)

lemma abs_pathInf_sub_le (x y : Path) (τ : TimeChange) (r : ℝ)
    (h : ∀ t, |x.val (τ t)-y.val t| ≤ r) : |pathInf x-pathInf y| ≤ r := by
  have hy : pathInf x-r ≤ pathInf y := (le_pathInf_iff y _).mpr fun t => by
    have h1 := (abs_le.mp (h t)).2
    have h2 := pathInf_le x (τ t)
    linarith
  have hx : pathInf y-r ≤ pathInf x := (le_pathInf_iff x _).mpr fun t => by
    have h1 := (abs_le.mp (h (τ.symm t))).1
    have h2 := pathInf_le y (τ.symm t)
    simp only [OrderIso.apply_symm_apply] at h1
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma edist_pathInf_le_matching (x y : Path) (τ : TimeChange) :
    edist (pathInf x) (pathInf y) ≤ matchingError x y τ := by
  by_cases htop : matchingError x y τ=⊤
  · simp only [htop,le_top]
  have hp (t : Time) : |x.val (τ t)-y.val t| ≤ (matchingError x y τ).toReal := by
    have ht : edist (x.val (τ t)) (y.val t) ≤ matchingError x y τ := le_iSup (fun t => edist (x.val (τ t)) (y.val t)) t
    rw [edist_dist,Real.dist_eq] at ht
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp ht
  rw [edist_dist,Real.dist_eq]
  calc
    ENNReal.ofReal |pathInf x-pathInf y| ≤ ENNReal.ofReal (matchingError x y τ).toReal :=
      ENNReal.ofReal_le_ofReal (abs_pathInf_sub_le x y τ _ hp)
    _ = matchingError x y τ := ENNReal.ofReal_toReal htop

lemma edist_pathInf_le_j1 (x y : Path) : edist (pathInf x) (pathInf y) ≤ j1EDist x y := by
  apply le_iInf
  intro τ
  exact (edist_pathInf_le_matching x y τ).trans (le_max_right _ _)

lemma continuous_pathInf : Continuous pathInf := by
  obtain ⟨m,hm,hmt⟩ := WP.Probability.SpineClassical.classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  have hd (x y : Path) : edist x y=j1EDist x y := congrFun (congrFun hm x) y
  have hl : LipschitzWith 1 pathInf := by
    apply LipschitzWith.of_edist_le
    intro x y
    simpa only [hd,ENNReal.coe_one,one_mul] using edist_pathInf_le_j1 x y
  exact hl.continuous

private abbrev RationalTime := Icc (0 : ℚ) 1

private def rationalTime (q : RationalTime) : Time :=
  ⟨(q.val : ℝ), by
    exact ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩⟩

private lemma le_pathInf_iff_rational (x : Path) (a : ℝ) :
    a ≤ pathInf x ↔ ∀ q : RationalTime, a ≤ x.val (rationalTime q) := by
  rw [le_pathInf_iff]
  refine ⟨fun h q => h (rationalTime q), ?_⟩
  intro h t
  by_cases ht : t.val = 1
  · have hLast : rationalTime ⟨1, by norm_num⟩ = t := Subtype.ext (by simpa [rationalTime] using ht.symm)
    exact hLast ▸ h ⟨1, by norm_num⟩
  · by_contra! hta
    obtain ⟨δ, hδ, hClose⟩ :=
      Metric.continuousWithinAt_iff.mp (x.cadlag.isRightContinuous t) (a-x.val t) (sub_pos.mpr hta)
    have hUpper : t.val < min 1 (t.val+δ) :=
      lt_min (lt_of_le_of_ne t.property.2 ht) (lt_add_of_pos_right _ hδ)
    obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn hUpper
    let u : RationalTime :=
      ⟨q, ⟨by exact_mod_cast t.property.1.trans hqL.le,
        by exact_mod_cast hqU.le.trans (min_le_left _ _)⟩⟩
    have hDist : dist (rationalTime u) t < δ := by
      change dist (q : ℝ) t.val < δ
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqL)]
      have hb := hqU.trans_le (min_le_right (1 : ℝ) (t.val+δ))
      linarith
    have hValue := hClose (show rationalTime u ∈ Ioi t from hqL) hDist
    rw [Real.dist_eq, abs_lt] at hValue
    linarith [h u, hValue.2]

lemma measurable_pathInf : Measurable pathInf := by
  apply measurable_of_Ici
  intro a
  rw [show pathInf ⁻¹' Ici a = ⋂ q : RationalTime,
      (fun x : Path => x.val (rationalTime q)) ⁻¹' Ici a by
    ext x
    simp only [mem_preimage, mem_Ici, mem_iInter, le_pathInf_iff_rational]]
  exact MeasurableSet.iInter fun q =>
    ((measurable_pi_apply (rationalTime q)).comp
      (show Measurable Path.val from Measurable.of_comap_le le_rfl)) measurableSet_Ici

end WP.V5.Brownian.BC.PathMinimum
