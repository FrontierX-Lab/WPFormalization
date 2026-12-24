import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeightGridLimit

/-! For continuous limiting heights, a strict separating level at two
brackets supplies the uniform margins needed on the actual finite grid. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common

private theorem strict_height_low_window (profile : C(I,ℝ))
    (x a y : I) (hxa : x < a) (hay : a < y) (c : ℝ) (hC : profile a < c) :
    ∃ l r : I, x ≤ l ∧ l < r ∧ r ≤ y ∧ ∀ z ∈ Ioo l r, profile z ≤ c := by
  let U := Ioo x y ∩ {z : I | profile z < c}
  have ha : a ∈ U := ⟨⟨hxa,hay⟩,hC⟩
  have hU : IsOpen U := isOpen_Ioo.inter (isOpen_lt profile.continuous continuous_const)
  obtain ⟨l,r,hA,hSub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨x,hxa⟩ ⟨y,hay⟩).mp (hU.mem_nhds ha)
  have hLR : l < r := hA.1.trans hA.2
  have hIn : Ioo l r ⊆ Ioo x y := fun _ hz => (hSub hz).1
  have hEnds := (Ioo_subset_Ioo_iff hLR).mp hIn
  exact ⟨l,r,hEnds.1,hLR,hEnds.2,fun z hz => (show profile z < c from (hSub hz).2).le⟩

/-- Four strict limiting brackets give two visits of an actual common
ancestor with times in the corresponding prescribed limiting windows. -/
theorem eventually_original_spine_same_vertex_visits_of_strict_height
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (profile : C(I,ℝ))
    (hHeight : Tendsto (fun n => reverseContourClock (finiteNormalizedContourHeight (tree n).val)) atTop (𝓝 profile))
    (x₀ x₁ y₀ y₁ a p q b : I)
    (ha : a ∈ Ioo x₀ x₁) (hp : p ∈ Ioo x₀ x₁) (hq : q ∈ Ioo y₀ y₁) (hb : b ∈ Ioo y₀ y₁)
    (hap : a < p) (hpq : p < q) (hqb : q < b)
    (c : ℝ) (hLowA : profile a < c) (hLowB : profile b < c)
    (hHigh : ∀ z ∈ Icc p q, c < profile z) :
    ∀ᶠ n in atTop,
      ∃ (i j : ℕ) (hi : i ≤ (finiteContourOppositeVisits (tree n).val).length)
        (hj : j ≤ (finiteContourOppositeVisits (tree n).val).length),
        finiteOriginIndexedSpineTime (tree n) i hi ∈ Ioo x₀ x₁ ∧
        finiteOriginIndexedSpineTime (tree n) j hj ∈ Ioo y₀ y₁ ∧
        finiteOriginIndexedSpineVertex (tree n) i = finiteOriginIndexedSpineVertex (tree n) j := by
  obtain ⟨m,hm,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hpq.le) profile.continuous.continuousOn
  have hm' := hHigh m hm
  let ρ := min (c-profile a) (min (c-profile b) (profile m-c))/2
  have hρ : 0 < ρ := half_pos (lt_min (sub_pos.mpr hLowA) (lt_min (sub_pos.mpr hLowB) (sub_pos.mpr hm')))
  have hRhoTwice : 2*ρ = min (c-profile a) (min (c-profile b) (profile m-c)) := by dsimp only [ρ]; ring
  have hρA : 2*ρ ≤ c-profile a := by rw [hRhoTwice]; exact min_le_left _ _
  have hρB : 2*ρ ≤ c-profile b := by rw [hRhoTwice]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρM : 2*ρ ≤ profile m-c := by rw [hRhoTwice]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a₀,a₁,ha₀,ha01,ha₁,hA⟩ :=
    strict_height_low_window profile x₀ a p ha.1 hap (c-ρ) (by linarith only [hρ,hρA])
  obtain ⟨b₀,b₁,hb₀,hb01,hb₁,hB⟩ :=
    strict_height_low_window profile q b y₁ hqb hb.2 (c-ρ) (by linarith only [hρ,hρB])
  obtain ⟨p₁,hp₁,hp₁'⟩ := exists_between (lt_min hp.2 hpq)
  obtain ⟨q₀,hq₀,hq₀'⟩ := exists_between (max_lt (hp₁'.trans_le (min_le_right _ _)) hq.1)
  have hH (z : I) (hz : z ∈ Icc p q) : c+ρ ≤ profile z := by
    have hh : profile m ≤ profile z := hMin hz
    linarith only [hρ.le,hρM,hh]
  filter_upwards [eventually_original_spine_same_vertex_visits_of_height_brackets tree hSize profile hHeight
    a₀ a₁ p p₁ q₀ q b₀ b₁ ha01 ha₁ hp₁ ((le_max_left _ _).trans hq₀.le) hq₀' hb₀ hb01 c ρ hρ hA hB hH]
    with n hn
  obtain ⟨i,j,hi,hj,hi',hj',hSame⟩ := hn
  exact ⟨i,j,hi,hj,⟨ha₀.trans_lt hi'.1,hi'.2.trans (hp₁'.trans_le (min_le_left _ _))⟩,
    ⟨(le_max_right _ _).trans_lt (hq₀.trans hj'.1),hj'.2.trans_le hb₁⟩,hSame⟩

end WP.V5.Brownian.BC
