import Papers.WP.Proof.Topology.PlanarCellExtensions

noncomputable section
open Set Schoenflies
open WP.Topology.PlanarSquareSecondCuts WP.Topology.PlanarSquareOuterArc
open WP.Topology.PlanarArcParameters WP.Topology.PlanarOuterArcParameters
open WP.Topology.PlanarCrosscutClosedCells WP.Topology.PlanarRingCells
open WP.Topology.PlanarRingCellIntersection

namespace WP.Topology.PlanarRingGluing

/-- Data constructed by the two crosscut arguments, with no extension field. -/
structure CutData (C : Set Plane) where
  l : ℝ
  r : ℝ
  A : Set Plane
  B : Set Plane
  hl : l < -1
  hr : 1 < r
  crosscut : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0)
  cut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B
  upper : IsCrosscut (A ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (threeSides 1) leftPoint rightPoint
  lower : IsCrosscut (B ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (threeSides (-1)) leftPoint rightPoint

namespace CutData

def chosen {C : Set Plane} (hC : IsJordanCurve C) (hsq : Plane.closedSquare 0 1 ⊆ inside C) : CutData C :=
  Classical.choice (by
    obtain ⟨l,r,hl,hr,h⟩ := PlanarHorizontalCrosscut.exists_horizontal_crosscut hC (by
      intro t ht
      apply hsq
      change max |t - 0| |(0:ℝ) - 0| ≤ 1
      simpa only [sub_zero,abs_zero] using max_le (abs_le.mpr ht) (by norm_num : (0:ℝ) ≤ 1))
    obtain ⟨A,B,hcut,hu,hd⟩ := exists_two_second_crosscuts hl hr h hsq
    exact ⟨⟨l,r,A,B,hl,hr,h,hcut,hu,hd⟩⟩)

abbrev upperSet {C : Set Plane} (d : CutData C) := upperCell d.A d.l d.r
abbrev lowerSet {C : Set Plane} (d : CutData C) := lowerCell d.B d.l d.r

lemma union_eq {C : Set Plane} (d : CutData C) :
    d.upperSet ∪ d.lowerSet = closedRegion C \ Plane.openSquare 0 1 :=
  cells_union_exact_annulus d.hl d.hr d.crosscut d.cut d.upper d.lower

lemma inter_eq {C : Set Plane} (d : CutData C) :
    d.upperSet ∩ d.lowerSet = leftConnector d.l ∪ rightConnector d.r :=
  cells_inter_exact_connectors d.hl d.hr d.crosscut d.cut d.upper d.lower

lemma compact_closedRegion {C : Set Plane} (hC : IsJordanCurve C) : IsCompact (closedRegion C) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_union_inside (jordan_curve_theorem hC))
    (hC.isCompact.isBounded.union (jordan_curve_theorem hC).isBounded_inside)

lemma compact_upper {C : Set Plane} (d : CutData C) : IsCompact d.upperSet :=
  compact_closedRegion (d.upper.isJordanCurve_union (cutPair_diameter_outerArc d.hl d.hr d.crosscut d.cut).symm)

lemma compact_lower {C : Set Plane} (d : CutData C) : IsCompact d.lowerSet :=
  compact_closedRegion (d.lower.isJordanCurve_union (cutPair_diameter_outerArc d.hl d.hr d.crosscut d.cut.symm).symm)

lemma inner_subset {C : Set Plane} (d : CutData C) : modelCurve ⊆ d.upperSet ∪ d.lowerSet := by
  rw [← threeSides_union_modelCurve]
  rintro x (hx | hx)
  · exact Or.inl (Or.inl (Or.inr hx))
  · exact Or.inr (Or.inl (Or.inr hx))

lemma outer_subset {C : Set Plane} (d : CutData C) : C ⊆ d.upperSet ∪ d.lowerSet := by
  intro x hx
  have hx' : x ∈ d.A ∪ d.B := by simpa only [d.cut.union_eq] using hx
  rcases hx' with hx | hx
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hx))))

end CutData

lemma parameter_image {A B : Set Plane} {p q u v : Plane} (a : ArcParameter A p q)
    (b : ArcParameter B u v) (F : Plane → Plane)
    (hF : ∀ t ∈ unitInterval, F (a.map t) = b.map t) : F '' A = B := by
  rw [← a.image_eq,← b.image_eq,image_image]
  exact image_congr hF

/-- Compatible ambient extensions on the two actual Jordan pieces glue to a
homeomorphism of their closed annuli, fixing the entire inner square boundary. -/
theorem exists_ring_gluing {Cs Ct : Set Plane} (s : CutData Cs) (t : CutData Ct) :
    ∃ H : ↥(s.upperSet ∪ s.lowerSet) ≃ₜ ↥(t.upperSet ∪ t.lowerSet),
      (∀ x, x.val ∈ modelCurve → (H x).val = x.val) ∧
      (fun x : ↥(s.upperSet ∪ s.lowerSet) => (H x).val) '' {x | x.val ∈ Cs} = Ct := by
  obtain ⟨Fu,hFu,hul,hur,hui,huo⟩ := PlanarCellExtensions.exists_cell_extension
    s.hl s.hr t.hl t.hr s.crosscut t.crosscut s.cut t.cut (by norm_num : (1:ℝ) ≠ 0) s.upper t.upper
  obtain ⟨Fd,hFd,hdl,hdr,hdi,hdo⟩ := PlanarCellExtensions.exists_cell_extension
    s.hl s.hr t.hl t.hr s.crosscut t.crosscut s.cut.symm t.cut.symm (by norm_num : (-1:ℝ) ≠ 0) s.lower t.lower
  have hagree : EqOn Fu Fd (s.upperSet ∩ s.lowerSet) := by
    intro x hx
    rw [s.inter_eq] at hx
    rcases hx with hx | hx
    · rw [← (leftParameter s.l s.hl).image_eq] at hx
      obtain ⟨u,hu,rfl⟩ := hx
      exact (hul u hu).trans (hdl u hu).symm
    · rw [← (rightParameter s.r s.hr).image_eq] at hx
      obtain ⟨u,hu,rfl⟩ := hx
      exact (hur u hu).trans (hdr u hu).symm
  have hoverlap : Fu '' (s.upperSet ∩ s.lowerSet) = t.upperSet ∩ t.lowerSet := by
    rw [s.inter_eq,t.inter_eq,image_union,
      parameter_image (leftParameter s.l s.hl) (leftParameter t.l t.hl) Fu hul,
      parameter_image (rightParameter s.r s.hr) (rightParameter t.r t.hr) Fu hur]
  obtain ⟨H,hHu,hHd⟩ := CompactClosedGluing.exists_glued_homeomorph
    s.upperSet s.lowerSet t.upperSet t.lowerSet s.compact_upper s.compact_lower Fu Fd hFu hFd hagree hoverlap
  refine ⟨H,?_,?_⟩
  · intro x hx
    rw [← threeSides_union_modelCurve] at hx
    rcases hx with hx | hx
    · rw [hHu x (Or.inl (Or.inr hx))]
      exact hui x.val hx
    · rw [hHd x (Or.inl (Or.inr hx))]
      exact hdi x.val hx
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change (H x).val ∈ Ct
      have hx' : x.val ∈ s.A ∪ s.B := by simpa only [s.cut.union_eq,mem_setOf_eq] using hx
      rcases hx' with hx | hx
      · rw [hHu x (Or.inl (Or.inl (Or.inl (Or.inr hx))))]
        exact t.cut.fst_subset (huo ▸ mem_image_of_mem Fu hx)
      · rw [hHd x (Or.inl (Or.inl (Or.inl (Or.inr hx))))]
        exact t.cut.snd_subset (hdo ▸ mem_image_of_mem Fd hx)
    · intro hy
      rw [← t.cut.union_eq] at hy
      rcases hy with hy | hy
      · rw [← huo] at hy
        obtain ⟨x,hx,rfl⟩ := hy
        refine ⟨⟨x,s.outer_subset (s.cut.fst_subset hx)⟩,s.cut.fst_subset hx,?_⟩
        exact hHu _ (Or.inl (Or.inl (Or.inl (Or.inr hx))))
      · rw [← hdo] at hy
        obtain ⟨x,hx,rfl⟩ := hy
        refine ⟨⟨x,s.outer_subset (s.cut.snd_subset hx)⟩,s.cut.snd_subset hx,?_⟩
        exact hHd _ (Or.inl (Or.inl (Or.inl (Or.inr hx))))

end WP.Topology.PlanarRingGluing
