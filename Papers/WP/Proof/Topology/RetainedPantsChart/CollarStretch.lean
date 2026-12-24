import Papers.WP.Proof.Topology.RetainedPantsChart.CollarCylinder
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.PlanarCapping

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Set Metric Function Topology
open scoped unitInterval

namespace WP.Topology.RetainedPantsChart
open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary

local instance : T2Space StockPants := orientable_quotient_t2 0 3 (Or.inr (by decide))

def collarClosedCoordinates (j : Fin 3) : (UnitCircle × I) ≃ₜ closedCollar j 1 := by
  have hRange : Set.range (collarCylinder j) = closedCollar j 1 := by
    ext x
    change (∃ p : UnitCircle × I, collarCylinder j p = x) ↔
      ∃ s : UnitCircle, ∃ d : I, d.val ≤ 1 ∧ collarCylinder j (s,d) = x
    constructor
    · rintro ⟨⟨s,d⟩,he⟩
      exact ⟨s,d,d.property.2,he⟩
    · rintro ⟨s,d,_,he⟩
      exact ⟨(s,d),he⟩
  exact ((continuous_collarCylinder j).isClosedEmbedding (collarCylinder_injective j)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hRange)

@[simp] theorem collarClosedCoordinates_val (j : Fin 3) (p : UnitCircle × I) :
    (collarClosedCoordinates j p).val = collarCylinder j p := rfl

private def stretchDepth (d : I) : I :=
  ⟨(1 + d.val) / 2, by linarith [d.property.1], by linarith [d.property.2]⟩

private theorem continuous_stretchDepth : Continuous stretchDepth := by
  apply Continuous.subtype_mk
  exact (continuous_const.add continuous_subtype_val).div_const _

private theorem stretchDepth_injective : Injective stretchDepth := by
  intro x y h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  change (1 + x.val) / 2 = (1 + y.val) / 2 at he
  linarith

private theorem stretchDepth_ge (d : I) : (1 / 2 : ℝ) ≤ (stretchDepth d : ℝ) := by
  change 1 / 2 ≤ (1 + d.val) / 2
  linarith [d.property.1]

open Classical in
/-- Push a free boundary to the mid-depth inside its original collar,
leaving the complement of the collar fixed. -/
def stretchStockCollar (j : Fin 3) (x : StockPants) : StockPants :=
  if hx : x ∈ closedCollar j 1 then
    let p := (collarClosedCoordinates j).symm ⟨x,hx⟩
    collarCylinder j (p.1,stretchDepth p.2)
  else x

theorem stretchStockCollar_on (j : Fin 3) (s : UnitCircle) (d : I) :
    stretchStockCollar j (collarCylinder j (s,d)) = collarCylinder j (s,stretchDepth d) := by
  have h : collarCylinder j (s,d) ∈ closedCollar j 1 := ⟨s,d,d.property.2,rfl⟩
  rw [stretchStockCollar, dif_pos h]
  have he : (⟨collarCylinder j (s,d),h⟩ : closedCollar j 1) =
      collarClosedCoordinates j (s,d) := Subtype.ext rfl
  rw [he, Homeomorph.symm_apply_apply]

def halfDepth : I := ⟨1/2, by norm_num, by norm_num⟩

@[simp] theorem halfDepth_val : halfDepth.val = 1/2 := rfl

theorem stretchStockCollar_on_zero (j : Fin 3) (s : UnitCircle) :
    stretchStockCollar j (collarCylinder j (s,0)) = collarCylinder j (s,halfDepth) := by
  rw [stretchStockCollar_on]
  have he : stretchDepth 0 = halfDepth := by
    apply Subtype.ext
    change (1 + (0 : ℝ)) / 2 = 1/2
    norm_num
  rw [he]

theorem openCollar_subset_closedCollar (j : Fin 3) {r s : ℝ} (h : r ≤ s) :
    openCollar j r ⊆ closedCollar j s := by
  rintro x ⟨p,d,hd,he⟩
  exact ⟨p,d,hd.le.trans h,he⟩

theorem stretchStockCollar_eq_self (j : Fin 3) {x : StockPants} (hx : x ∉ openCollar j 1) :
    stretchStockCollar j x = x := by
  by_cases h : x ∈ closedCollar j 1
  · obtain ⟨s,d,hd,rfl⟩ := h
    have he : d = 1 := Subtype.ext <| le_antisymm hd <| not_lt.mp fun h' => hx ⟨s,d,h',rfl⟩
    subst d
    have hOne : stretchDepth 1 = 1 := by
      apply Subtype.ext
      change (1 + (1 : ℝ)) / 2 = 1
      norm_num
    rw [stretchStockCollar_on,hOne]
  · rw [stretchStockCollar,dif_neg h]

theorem continuous_stretchStockCollar (j : Fin 3) : Continuous (stretchStockCollar j) := by
  let U := closedCollar j 1
  let V := (openCollar j 1)ᶜ
  have hU : IsClosed U := (closedCollar_compact j 1).isClosed
  have hV : IsClosed V := (isOpen_openCollar j 1 le_rfl).isClosed_compl
  have hCover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ openCollar j 1
    · exact Or.inl (openCollar_subset_closedCollar j le_rfl hx)
    · exact Or.inr hx
  have hOnU : ContinuousOn (stretchStockCollar j) U := by
    rw [continuousOn_iff_continuous_restrict]
    have he : U.domRestrict (stretchStockCollar j) =
        (fun p : UnitCircle × I => collarCylinder j (p.1,stretchDepth p.2)) ∘
          (collarClosedCoordinates j).symm := by
      funext x
      change stretchStockCollar j x.val = _
      rw [stretchStockCollar, dif_pos x.property]
      rfl
    rw [he]
    exact ((continuous_collarCylinder j).comp (continuous_fst.prodMk
      (continuous_stretchDepth.comp continuous_snd))).comp (collarClosedCoordinates j).symm.continuous
  have hOnV : ContinuousOn (stretchStockCollar j) V :=
    continuous_id.continuousOn.congr (fun _ hx => stretchStockCollar_eq_self j hx)
  exact continuousOn_univ.mp (hCover ▸ (hOnU.union_of_isClosed hOnV hU hV))

theorem stretchStockCollar_injective (j : Fin 3) : Injective (stretchStockCollar j) := by
  intro x y h
  by_cases hx : x ∈ closedCollar j 1
  · obtain ⟨s,d,_,rfl⟩ := hx
    rw [stretchStockCollar_on] at h
    by_cases hy : y ∈ closedCollar j 1
    · obtain ⟨t,e,_,rfl⟩ := hy
      rw [stretchStockCollar_on] at h
      have he := collarCylinder_injective j h
      have hst : s = t := congrArg Prod.fst he
      have hde : d = e := stretchDepth_injective (congrArg Prod.snd he)
      rw [hst,hde]
    · rw [stretchStockCollar,dif_neg hy] at h
      exact (hy ⟨s,stretchDepth d,(stretchDepth d).property.2,h⟩).elim
  · rw [stretchStockCollar,dif_neg hx] at h
    by_cases hy : y ∈ closedCollar j 1
    · obtain ⟨t,e,_,rfl⟩ := hy
      rw [stretchStockCollar_on] at h
      exact (hx ⟨t,stretchDepth e,(stretchDepth e).property.2,h.symm⟩).elim
    · rwa [stretchStockCollar,dif_neg hy] at h

theorem range_stretchStockCollar (j : Fin 3) :
    range (stretchStockCollar j) = (openCollar j (1/2))ᶜ := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    by_cases hw : w ∈ closedCollar j 1
    · obtain ⟨s,d,_,rfl⟩ := hw
      rw [stretchStockCollar_on]
      rintro ⟨t,e,he,hh⟩
      have hde : e = stretchDepth d := congrArg Prod.snd (collarCylinder_injective j hh)
      exact (not_lt.mpr (stretchDepth_ge d)) (hde ▸ he)
    · rw [stretchStockCollar,dif_neg hw]
      exact fun h => hw (openCollar_subset_closedCollar j (by norm_num) h)
  · intro hx
    by_cases hx' : x ∈ closedCollar j 1
    · obtain ⟨s,d,_,rfl⟩ := hx'
      have h : (1 / 2 : ℝ) ≤ d.val := not_lt.mp fun h => hx ⟨s,d,h,rfl⟩
      let e : I := ⟨2 * d.val - 1, by linarith, by linarith [d.property.2]⟩
      have he : stretchDepth e = d := Subtype.ext (by
        change (1 + (2 * d.val - 1)) / 2 = d.val
        ring)
      exact ⟨collarCylinder j (s,e),by rw [stretchStockCollar_on,he]⟩
    · exact ⟨x,by rw [stretchStockCollar,dif_neg hx']⟩

/-- The outer complement of the inner closed collar is the image of the
original points after stretching, with the new frontier removed. -/
theorem closedCollar_eq_open_union_level (j : Fin 3) (δ : I) :
    closedCollar j δ.val = openCollar j δ.val ∪ range (fun s : UnitCircle => collarCylinder j (s,δ)) := by
  ext x
  constructor
  · rintro ⟨s,d,hd,rfl⟩
    by_cases h : d = δ
    · subst d
      exact Or.inr (mem_range_self s)
    · exact Or.inl ⟨s,d,lt_of_le_of_ne hd (fun h' => h (Subtype.ext h')),rfl⟩
  · rintro (⟨s,d,hd,he⟩ | ⟨s,rfl⟩)
    · exact ⟨s,d,hd.le,he⟩
    · exact ⟨s,δ,le_rfl,rfl⟩

end WP.Topology.RetainedPantsChart
