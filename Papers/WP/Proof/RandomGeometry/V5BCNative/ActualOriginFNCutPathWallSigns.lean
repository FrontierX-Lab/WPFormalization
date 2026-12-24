import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration

/-! An original lifted wall occurs in a chamber path exactly when it
separates its endpoints. This identifies the physical separating walls
without an arbitrary combinatorial choice of crossings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree SimpleGraph
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

local notation "V" => Vertex Γ cut
local notation "G" => dualGraph Γ cut
local notation "R[" v "]" => componentRegion Γ cut v
local notation "pos[" L ";" v "]" => positiveChamber Γ cut L v

private theorem actual_origin_cut_wallSign_iff_at (L : LiftedWall Γ cut)
    (v : V) {z : ℍ} (hz : z ∈ R[v]) :
    pos[L;v] ↔ 0 < wallValue Γ cut L z := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact (same_wall_sign_of_component Γ cut L v hp hz).mp h
  · exact fun h => ⟨z,hz,h⟩

private theorem actual_origin_cut_closure_side (L : LiftedWall Γ cut)
    {v : V} {z : ℍ} (hz : z ∈ closure R[v]) :
    (pos[L;v] → 0 ≤ wallValue Γ cut L z) ∧
      (¬pos[L;v] → wallValue Γ cut L z ≤ 0) := by
  obtain ⟨p,hp⟩ := componentRegion_nonempty Γ cut v
  constructor
  · intro h
    exact closure_component_wallValue_nonneg Γ cut L v hp
      ((actual_origin_cut_wallSign_iff_at Γ cut L v hp).mp h) hz
  · intro h
    have hn := (actual_origin_cut_wallSign_iff_at Γ cut L v hp).not.mp h
    exact closure_component_wallValue_nonpos Γ cut L v hp
      (lt_of_le_of_ne (le_of_not_gt hn) ((mem_cutOpen_iff_wallValue Γ cut p).mp hp.1 L)) hz

private theorem actual_origin_cut_other_wall_preserves_sign (hCut : IsSimpleCut Γ cut)
    {L K : LiftedWall Γ cut} (hLK : L ≠ K) {x y : V}
    (hx : K.val ⊆ frontier R[x]) (hy : K.val ⊆ frontier R[y]) :
    pos[L;x] ↔ pos[L;y] := by
  obtain ⟨f,_,hf⟩ := native_lifted_wall_isLine Γ cut K
  have hz := hf.subset (mem_range_self (f := f) 0)
  have hn := fun h => Set.disjoint_left.mp (native_lifted_walls_disjoint Γ cut hCut hLK)
    ((wallValue_eq_zero_iff Γ cut L (f 0)).mp h) hz
  have hX := actual_origin_cut_closure_side Γ cut L (frontier_subset_closure (hx hz))
  have hY := actual_origin_cut_closure_side Γ cut L (frontier_subset_closure (hy hz))
  constructor
  · intro hp
    by_contra h
    exact hn (le_antisymm (hY.2 h) (hX.1 hp))
  · intro hp
    by_contra h
    exact hn (le_antisymm (hX.2 h) (hY.1 hp))

/-- The edge for a genuine lifted line occurs in the original simple
chamber path precisely when that line separates the two end chambers. -/
theorem actual_origin_cut_path_edge_iff_separates (hCut : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) {a b : V} (hab : a ≠ b)
    (ha : L.val ⊆ frontier R[a]) (hb : L.val ⊆ frontier R[b])
    {x y : V} (p : (G).Walk x y) (hp : p.IsPath) :
    s(a,b) ∈ p.edges ↔ ¬ (pos[L;x] ↔ pos[L;y]) := by
  classical
  induction p with
  | nil => simp
  | @cons x z y hxz p ih =>
    have hTail : p.IsPath := by
      apply Walk.IsPath.mk'
      have hSupport := hp.support_nodup
      rw [Walk.support_cons] at hSupport
      exact (List.nodup_cons.mp hSupport).2
    have ht := ih hTail
    obtain ⟨hxzne,K,hx,hz⟩ := hxz
    rw [Walk.edges_cons,List.mem_cons]
    by_cases hLK : L = K
    · subst K
      have he : s(a,b) = s(x,z) := by
        rcases same_wall_neighbor_pairs Γ cut hCut L hab hxzne ha hb hx hz with h | h
        · rw [h.1,h.2]
        · rw [h.1,h.2,Sym2.eq_swap]
      have hNo : s(a,b) ∉ p.edges := by
        rw [he]
        have hn := hp.isTrail.edges_nodup
        rw [Walk.edges_cons] at hn
        exact (List.nodup_cons.mp hn).1
      have hSign : ¬ (pos[L;x] ↔ pos[L;z]) :=
        positiveChamber_ne_of_common_wall Γ cut hCut L hxzne hx hz
      tauto
    · have he : s(a,b) ≠ s(x,z) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hLK (common_wall_unique Γ cut hCut hab ha hb hx hz)
        · exact hLK (common_wall_unique Γ cut hCut hab ha hb hz hx)
      have hSign := actual_origin_cut_other_wall_preserves_sign Γ cut hCut hLK hx hz
      tauto

private theorem actual_origin_open_lineMap_zero_iff (a₀ b₀ : ℝ) (hA : a₀ ≠ 0) (hB : b₀ ≠ 0) :
    ¬ (0 < a₀ ↔ 0 < b₀) ↔ ∃ t : Ioo (0 : ℝ) 1,
      (1-t.val)*a₀+t.val*b₀ = 0 := by
  constructor
  · intro h
    have hOpp : a₀ < 0 ∧ 0 < b₀ ∨ 0 < a₀ ∧ b₀ < 0 := by
      rcases lt_or_gt_of_ne hA with ha' | ha' <;>
        rcases lt_or_gt_of_ne hB with hb' | hb'
      · exact (h (iff_of_false ha'.not_gt hb'.not_gt)).elim
      · exact Or.inl ⟨ha',hb'⟩
      · exact Or.inr ⟨ha',hb'⟩
      · exact (h (iff_of_true ha' hb')).elim
    have ht : a₀/(a₀-b₀) ∈ Ioo (0 : ℝ) 1 := by
      rcases hOpp with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
      · have hd : a₀-b₀ < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg ha' hd,(div_lt_iff_of_neg hd).2 (by linarith)⟩
      · have hd : 0 < a₀-b₀ := by linarith
        exact ⟨div_pos ha' hd,(div_lt_iff₀ hd).2 (by linarith)⟩
    refine ⟨⟨a₀/(a₀-b₀),ht⟩,?_⟩
    change (1-a₀/(a₀-b₀))*a₀+a₀/(a₀-b₀)*b₀ = 0
    have hd : a₀-b₀ ≠ 0 := by rcases hOpp with h | h <;> linarith [h.1,h.2]
    field_simp [hd]
    ring
  · rintro ⟨t,ht⟩ h
    change (1-t.val)*a₀+t.val*b₀ = 0 at ht
    by_cases ha' : 0 < a₀
    · have hP := mul_pos (sub_pos.mpr t.property.2) ha'
      have hQ := mul_pos t.property.1 (h.mp ha')
      linarith
    · have hN := mul_neg_of_pos_of_neg (sub_pos.mpr t.property.2)
        (lt_of_le_of_ne (le_of_not_gt ha') hA)
      have hM := mul_neg_of_pos_of_neg t.property.1
        (lt_of_le_of_ne (le_of_not_gt (h.not.mp ha')) hB)
      linarith


/-- A Klein segment joining points in two true chambers crosses a
particular separating wall exactly when its edge occurs in their path. -/
theorem actual_origin_cut_chord_hits_iff_path_edge (hCut : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) {a b : V} (hab : a ≠ b)
    (ha : L.val ⊆ frontier R[a]) (hb : L.val ⊆ frontier R[b])
    {x y : V} (p : (G).Walk x y) (hp : p.IsPath)
    {z w : ℍ} (hz : z ∈ R[x]) (hw : w ∈ R[y]) :
    s(a,b) ∈ p.edges ↔ ∃ t : Ioo (0 : ℝ) 1,
      kleinSegment z w ⟨t.val,t.property.1.le,t.property.2.le⟩ ∈ L.val := by
  rw [actual_origin_cut_path_edge_iff_separates Γ cut hCut L hab ha hb p hp,
    actual_origin_cut_wallSign_iff_at Γ cut L x hz,actual_origin_cut_wallSign_iff_at Γ cut L y hw]
  let a₀ := wallValue Γ cut L z
  let b₀ := wallValue Γ cut L w
  have hA : a₀ ≠ 0 := (mem_cutOpen_iff_wallValue Γ cut z).mp hz.1 L
  have hB : b₀ ≠ 0 := (mem_cutOpen_iff_wallValue Γ cut w).mp hw.1 L
  have hLine (t : Icc (0 : ℝ) 1) : wallValue Γ cut L (kleinSegment z w t) =
      (1-t.val)*a₀+t.val*b₀ := by
    dsimp only [wallValue,a₀,b₀]
    rw [klein_kleinSegment,←AffineMap.lineMap_apply_module,
      ContinuousAffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
  simp_rw [←wallValue_eq_zero_iff,hLine]
  change ¬ (0 < a₀ ↔ 0 < b₀) ↔ _
  exact actual_origin_open_lineMap_zero_iff a₀ b₀ hA hB

/-- The strict side of an ideal point in a genuine chamber's Klein
closure is the same as the strict side of that original chamber. -/
theorem actual_origin_cut_ideal_wall_sign (L : LiftedWall Γ cut)
    (c : V) {U : ℂ} (hU : U ∈ closure (klein '' R[c])) (hn : wallAffine Γ cut L U ≠ 0) :
    pos[L;c] ↔ 0 < wallAffine Γ cut L U := by
  classical
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut c
  by_cases h : pos[L;c]
  · have hAt : 0 < wallValue Γ cut L z :=
      (actual_origin_cut_wallSign_iff_at Γ cut L c hz).mp h
    have hAll : klein '' R[c] ⊆ {w | 0 ≤ wallAffine Γ cut L w} := by
      rintro _ ⟨x,hx,rfl⟩
      exact ((same_wall_sign_of_component Γ cut L c hz hx).mp hAt).le
    have hWeak := closure_minimal hAll
      (isClosed_le continuous_const (wallAffine Γ cut L).continuous) hU
    exact iff_of_true h (lt_of_le_of_ne hWeak (Ne.symm hn))
  · have hAt : ¬ 0 < wallValue Γ cut L z :=
      (actual_origin_cut_wallSign_iff_at Γ cut L c hz).not.mp h
    have hAll : klein '' R[c] ⊆ {w | wallAffine Γ cut L w ≤ 0} := by
      rintro _ ⟨x,hx,rfl⟩
      exact le_of_not_gt ((same_wall_sign_of_component Γ cut L c hz hx).not.mp hAt)
    have hWeak := closure_minimal hAll
      (isClosed_le (wallAffine Γ cut L).continuous continuous_const) hU
    exact iff_of_false h (not_lt_of_ge hWeak)

/-- A genuine open ideal Klein chord crosses a lifted wall precisely when
that wall occurs in the simple path of the actual cusp chambers. -/
theorem actual_origin_cut_ideal_chord_hits_iff_path_edge (hCut : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) {a b : V} (hab : a ≠ b)
    (ha : L.val ⊆ frontier R[a]) (hb : L.val ⊆ frontier R[b])
    {x y : V} (p : (G).Walk x y) (hp : p.IsPath) {U W : ℂ} (hne : U ≠ W)
    (hU₀ : ‖U‖ ≤ 1) (hW₀ : ‖W‖ ≤ 1)
    (hU : U ∈ closure (klein '' R[x])) (hW : W ∈ closure (klein '' R[y]))
    (hU' : wallAffine Γ cut L U ≠ 0) (hW' : wallAffine Γ cut L W ≠ 0) :
    s(a,b) ∈ p.edges ↔ ∃ z ∈ L.val, klein z ∈ openSegment ℝ U W := by
  rw [actual_origin_cut_path_edge_iff_separates Γ cut hCut L hab ha hb p hp,
    actual_origin_cut_ideal_wall_sign Γ cut L x hU hU',
    actual_origin_cut_ideal_wall_sign Γ cut L y hW hW']
  let f := wallAffine Γ cut L
  let a₀ := f U
  let b₀ := f W
  change ¬ (0 < a₀ ↔ 0 < b₀) ↔ _
  rw [actual_origin_open_lineMap_zero_iff a₀ b₀ hU' hW']
  have hf (t : ℝ) : f (AffineMap.lineMap U W t) = (1-t)*a₀+t*b₀ := by
    rw [ContinuousAffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
  constructor
  · rintro ⟨t,ht⟩
    let w := AffineMap.lineMap U W t.val
    have hw : w ∈ openSegment ℝ U W := lineMap_mem_openSegment ℝ U W t.property
    have hBall := openSegment_subset_ball_of_ne (z := (0 : ℂ)) (r := (1 : ℝ))
      (by simpa using hU₀) (by simpa using hW₀) hne hw
    let z := kleinHomeomorph.symm ⟨w,hBall⟩
    have hz : klein z = w := congrArg Subtype.val
      (kleinHomeomorph.apply_symm_apply ⟨w,hBall⟩)
    refine ⟨z,(wallValue_eq_zero_iff Γ cut L z).mp ?_,hz.symm ▸ hw⟩
    change f (klein z) = 0
    rw [hz]
    exact (hf t.val).trans ht
  · rintro ⟨z,hz,hw⟩
    rw [openSegment_eq_image_lineMap] at hw
    obtain ⟨t,ht,hEq⟩ := hw
    refine ⟨⟨t,ht⟩,?_⟩
    change (1-t)*a₀+t*b₀ = 0
    rw [←hf t,hEq]
    exact (wallValue_eq_zero_iff Γ cut L z).mpr hz

end WP.V5.Brownian.BC
