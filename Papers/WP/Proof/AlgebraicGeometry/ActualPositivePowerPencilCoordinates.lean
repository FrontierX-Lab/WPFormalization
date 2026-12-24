import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGlobalEvaluation

/-! Two equal-degree sections give reciprocal coordinates on their nonvanishing opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
    (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ}

local notation "G" => actualZariskiLineSectionRing_grade O u
local notation "L" => actualZariskiLinePowerSections O u

private abbrev toRing := actualZariskiLineSectionRing_gradeInclusion O u d
private abbrev W (s : L d) := actualZariskiLinePowerSections_nonvanishing O u s
private abbrev D (s : L d) (i : ι) := actualZariskiLinePowerSections_chartOpen O u s i
private abbrev V (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom
private abbrev hdv (s : L d) (i : ι) : D O u s i ≤ V O i := X.basicOpen_le (s.val i)
private abbrev hdw (s : L d) (i : ι) : D O u s i ≤ W O u s := le_iSup (D O u s) i

private theorem res_comp {A B C : X.Opens} (h : B ≤ A) (j : C ≤ B) (a : Γ(X, A)) :
    res j (res h a) = res (j.trans h) a := by
  change (X.presheaf.map (homOfLE j).op) ((X.presheaf.map (homOfLE h).op) a) =
    (X.presheaf.map (homOfLE (j.trans h)).op) a
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem read (s t : L d) (i : ι) :
    actualZariskiLineSectionRing_chartOpenEval O u s i (toRing O u t) =
      res (hdv O u s i) (t.val i) := by
  change res (hdv O u s i) (actualZariskiLineSectionRing_chart O u i
    (DirectSum.of L d t)) = _
  rw [actualZariskiLineSectionRing_chart_of]

private theorem mem (s : L d) : toRing O u s ∈ G d := ⟨s, rfl⟩
private theorem mem₁ (s : L d) : toRing O u s ∈ G (1 • d) := by
  rw [one_smul]
  exact mem O u s

/-- The actual fraction with denominator the first section and numerator the second. -/
def actualPositivePowerPencilCoordinate (s t : L d) : Γ(X, W O u s) :=
  actualZariskiLineSectionProj_globalEval O u s
    (Away.mk G (mem O u s) 1 (toRing O u t) (mem₁ O u t))

local notation "ratio" => actualPositivePowerPencilCoordinate O u

private theorem readRatio (s t : L d) (i : ι) :
    res (hdv O u s i) (t.val i) =
      res (hdv O u s i) (s.val i) * res (hdw O u s i) (ratio s t) := by
  have hs : IsUnit (actualZariskiLineSectionRing_chartOpenEval O u s i (toRing O u s)) := by
    rw [read]
    exact X.toRingedSpace.isUnit_res_basicOpen (s.val i)
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hs
  have he := actualZariskiLineSectionProj_chartEval_mk O u s i 1 (toRing O u t) (mem₁ O u t) c hc
  rw [read, pow_one] at he
  rw [read] at hc
  have hchart := actualZariskiLineSectionProj_globalEval_chart O u s
    (Away.mk G (mem O u s) 1 (toRing O u t) (mem₁ O u t)) i
  have hcoord : res (hdw O u s i) (ratio s t) = res (hdv O u s i) (t.val i) * c :=
    hchart.trans he
  rw [hcoord, mul_comm _ c, ← mul_assoc, hc, one_mul]

private theorem sameChart (hu : ∀ i j, IsUnit (u i j)) (s t : L d)
    (x : X) (i : ι) (hs : x ∈ D O u s i) (ht : x ∈ W O u t) : x ∈ D O u t i := by
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ht
  have h : x ∈ (⊤ : X.Opens) ⊓ (O i ⊓ O j) :=
    ⟨trivial, (hdv O u s i hs).2, (hdv O u t j hj).2⟩
  have h' : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓ D O u t j := ⟨h, hj⟩
  rw [← actualZariskiLinePowerSections_chartOpen_overlap O u t i j (hu i j)] at h'
  exact h'.2

/-- The other standard chart is cut out on this chart by the original fraction. -/
theorem actualPositivePowerPencilCoordinate_basicOpen (hu : ∀ i j, IsUnit (u i j)) (s t : L d) :
    X.basicOpen (ratio s t) = W O u s ⊓ W O u t := by
  have h (i : ι) : D O u s i ⊓ D O u t i = D O u s i ⊓ X.basicOpen (ratio s t) := by
    change D O u s i ⊓ X.basicOpen (t.val i) = _
    have hs : IsUnit (res (hdv O u s i) (s.val i)) :=
      X.toRingedSpace.isUnit_res_basicOpen (s.val i)
    rw [← X.basicOpen_res (f := t.val i) (homOfLE (hdv O u s i)).op, readRatio O u s t i,
      X.basicOpen_mul, X.basicOpen_of_isUnit hs,
      X.basicOpen_res (f := ratio s t) (homOfLE (hdw O u s i)).op, ← inf_assoc, inf_idem]
  apply le_antisymm
  · intro x hx
    have hs := X.basicOpen_le (ratio s t) hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hs
    have hm : x ∈ D O u s i ⊓ X.basicOpen (ratio s t) := ⟨hi, hx⟩
    rw [← h i] at hm
    exact ⟨hs, hdw O u t i hm.2⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx.1
    have hm : x ∈ D O u s i ⊓ D O u t i := ⟨hi, sameChart O u hu s t x i hi hx.2⟩
    rw [h i] at hm
    exact hm.2

private theorem readSmaller (s t : L d) (i : ι) {U : X.Opens} (h : U ≤ D O u s i) :
    res (h.trans (hdv O u s i)) (t.val i) =
      res (h.trans (hdv O u s i)) (s.val i) * res (h.trans (hdw O u s i)) (ratio s t) := by
  have e := congrArg (res h) (readRatio O u s t i)
  rwa [map_mul, res_comp, res_comp, res_comp] at e

/-- The two fractions are inverse on the entire original overlap. -/
theorem actualPositivePowerPencilCoordinate_reciprocal (hu : ∀ i j, IsUnit (u i j)) (s t : L d) :
    res (show W O u s ⊓ W O u t ≤ W O u s from inf_le_left) (ratio s t) *
      res (show W O u s ⊓ W O u t ≤ W O u t from inf_le_right) (ratio t s) = 1 := by
  let U := fun i => D O u s i ⊓ D O u t i
  have h (i : ι) : U i ≤ W O u s ⊓ W O u t :=
    inf_le_inf (hdw O u s i) (hdw O u t i)
  have hcover : W O u s ⊓ W O u t ≤ iSup U := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx.1
    exact Opens.mem_iSup.mpr ⟨i, hi, sameChart O u hu s t x i hi hx.2⟩
  refine X.sheaf.eq_of_locally_eq' U _ (fun i => homOfLE (h i)) hcover _ _ (fun i => ?_)
  let e : U i ≤ D O u s i := inf_le_left
  let f : U i ≤ D O u t i := inf_le_right
  have hs : IsUnit (res (e.trans (hdv O u s i)) (s.val i)) := by
    rw [← res_comp (hdv O u s i) e]
    exact (X.toRingedSpace.isUnit_res_basicOpen (s.val i)).map (res e)
  change res (h i) (_ * _) = res (h i) 1
  rw [map_mul, res_comp, res_comp, map_one]
  apply hs.mul_left_cancel
  rw [← mul_assoc, ← readSmaller O u s t i e, ← readSmaller O u t s i f, mul_one]

/-- On the whole frame window inside the first chart the product with its
coordinate is exactly the second section, including the structure sheaf action. -/
theorem actualPositivePowerPencilCoordinate_on_window (hu : ∀ i j, IsUnit (u i j))
    (s t : L d) (i : ι) :
    let k := inf_le_inf_right (O i) (le_top : W O u s ≤ ⊤)
    res k (t.val i) = res k (s.val i) *
      res (inf_le_left : W O u s ⊓ O i ≤ W O u s) (ratio s t) := by
  have h : W O u s ⊓ O i ≤ D O u s i := by
    intro x hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx.1
    have hj' := X.basicOpen_le (s.val j) hj
    have ht : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓ D O u s j :=
      ⟨⟨trivial, hx.2, hj'.2⟩, hj⟩
    rw [← actualZariskiLinePowerSections_chartOpen_overlap O u s i j (hu i j)] at ht
    exact ht.2
  exact readSmaller O u s t i h

end WP.AlgebraicGeometry
