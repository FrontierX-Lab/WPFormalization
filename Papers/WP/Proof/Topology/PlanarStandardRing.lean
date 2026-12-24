import Papers.WP.Proof.Topology.PlanarRingGluing

noncomputable section
open Set Schoenflies
open WP.Topology.PlanarSquareAnnulus WP.Topology.PlanarCrosscutClosedCells
open WP.Topology.PlanarRingGluing

namespace WP.Topology.PlanarStandardRing

def dilate : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (2:ℝ) (by norm_num)
abbrev outerCurve := dilate '' modelCurve

lemma image_openSquare : dilate '' Plane.openSquare 0 1 = Plane.openSquare 0 2 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change Plane.supNorm ((2:ℝ) • x - 0) < 2
    rw [sub_zero,supNorm_smul_nonneg _ (by norm_num)]
    have hx' : Plane.supNorm x < 1 := by simpa only [Plane.openSquare,Plane.supDist,sub_zero,mem_ofPred_eq] using hx
    linarith
  · intro hy
    have hy' : Plane.supNorm y < 2 := by simpa only [Plane.openSquare,Plane.supDist,sub_zero,mem_ofPred_eq] using hy
    refine ⟨(1/2:ℝ) • y,?_,?_⟩
    · change Plane.supNorm ((1/2:ℝ) • y - 0) < 1
      rw [sub_zero,supNorm_smul_nonneg _ (by norm_num)]
      linarith
    · change (2:ℝ) • ((1/2:ℝ) • y) = y
      rw [smul_smul]
      norm_num

lemma image_closedSquare : dilate '' Plane.closedSquare 0 1 = Plane.closedSquare 0 2 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change Plane.supNorm ((2:ℝ) • x - 0) ≤ 2
    rw [sub_zero,supNorm_smul_nonneg _ (by norm_num)]
    have hx' : Plane.supNorm x ≤ 1 := by simpa only [Plane.closedSquare,Plane.supDist,sub_zero,mem_ofPred_eq] using hx
    linarith
  · intro hy
    have hy' : Plane.supNorm y ≤ 2 := by simpa only [Plane.closedSquare,Plane.supDist,sub_zero,mem_ofPred_eq] using hy
    refine ⟨(1/2:ℝ) • y,?_,?_⟩
    · change Plane.supNorm ((1/2:ℝ) • y - 0) ≤ 1
      rw [sub_zero,supNorm_smul_nonneg _ (by norm_num)]
      linarith
    · change (2:ℝ) • ((1/2:ℝ) • y) = y
      rw [smul_smul]
      norm_num

lemma mem_outerCurve (y : Plane) : y ∈ outerCurve ↔ Plane.supNorm y = 2 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    change Plane.supNorm ((2:ℝ) • x) = 2
    rw [supNorm_smul_nonneg _ (by norm_num), show Plane.supNorm x = 1 from hx,mul_one]
  · intro hy
    refine ⟨(1/2:ℝ) • y,?_,?_⟩
    · change Plane.supNorm ((1/2:ℝ) • y) = 1
      rw [supNorm_smul_nonneg _ (by norm_num),hy]
      norm_num
    · change (2:ℝ) • ((1/2:ℝ) • y) = y
      rw [smul_smul]
      norm_num

lemma inside_outer : inside outerCurve = Plane.openSquare 0 2 := by
  rw [← PlanarSquareNormalization.image_inside,inside_modelCurve,image_openSquare]

lemma closed_outer : closedRegion outerCurve = Plane.closedSquare 0 2 := by
  rw [← PlanarCellExtensions.image_closedRegion,closedRegion,modelCurve_union_inside,image_closedSquare]

lemma jordan_outer : IsJordanCurve outerCurve :=
  PlanarNestedSquareCrosscut.jordan_image dilate isJordanCurve_modelCurve

lemma square_inside_outer : Plane.closedSquare 0 1 ⊆ inside outerCurve := by
  rw [inside_outer]
  intro x hx
  have hx' : Plane.supNorm x ≤ 1 := by simpa only [Plane.closedSquare,Plane.supDist,sub_zero,mem_ofPred_eq] using hx
  change Plane.supNorm (x - 0) < 2
  rw [sub_zero]
  linarith

/-- Every Jordan region containing the closed unit square has its closed
annulus homeomorphic to the standard square annulus, relative to the inner boundary. -/
theorem exists_shell_homeomorph {C : Set Plane} (hC : IsJordanCurve C)
    (hsq : Plane.closedSquare 0 1 ⊆ inside C) :
    ∃ K : Shell ≃ₜ ↥(closedRegion C \ Plane.openSquare 0 1),
      (∀ z, z.val ∈ modelCurve → (K z).val = z.val) ∧
      (∀ z, (K z).val ∈ C ↔ Plane.supNorm z.val = 2) := by
  let s := CutData.chosen jordan_outer square_inside_outer
  let t := CutData.chosen hC hsq
  obtain ⟨H,hHi,hHo⟩ := exists_ring_gluing s t
  have hs : {z : Plane | 1 ≤ Plane.supNorm z ∧ Plane.supNorm z ≤ 2} = s.upperSet ∪ s.lowerSet := by
    rw [s.union_eq,closed_outer]
    ext z
    simp only [Plane.closedSquare,Plane.openSquare,Plane.supDist,sub_zero,mem_setOf_eq,
      mem_sdiff,not_lt,and_comm]
  let K : Shell ≃ₜ ↥(closedRegion C \ Plane.openSquare 0 1) :=
    (Homeomorph.setCongr hs).trans (H.trans (Homeomorph.setCongr t.union_eq))
  refine ⟨K,?_,?_⟩
  · intro z hz
    exact hHi ((Homeomorph.setCongr hs) z) hz
  · intro z
    change (H ((Homeomorph.setCongr hs) z)).val ∈ C ↔ _
    constructor
    · intro hz
      have hz' : (H ((Homeomorph.setCongr hs) z)).val ∈
          (fun x : ↥(s.upperSet ∪ s.lowerSet) => (H x).val) '' {x | x.val ∈ outerCurve} := by
        simpa only [hHo] using hz
      obtain ⟨x,hx,he⟩ := hz'
      have he' : x = (Homeomorph.setCongr hs) z := H.injective (Subtype.ext he)
      have hval : x.val = z.val := congrArg (fun x : ↥(s.upperSet ∪ s.lowerSet) => x.val) he'
      apply (mem_outerCurve _).mp
      exact hval ▸ hx
    · intro hz
      have hx : ((Homeomorph.setCongr hs) z).val ∈ outerCurve := (mem_outerCurve _).mpr hz
      simpa only [hHo] using mem_image_of_mem (fun x : ↥(s.upperSet ∪ s.lowerSet) => (H x).val)
        (show ((Homeomorph.setCongr hs) z) ∈ {x : ↥(s.upperSet ∪ s.lowerSet) | x.val ∈ outerCurve} from hx)

end WP.Topology.PlanarStandardRing
