import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPrimitive
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPhysicalArcs

/-! The actual projected corner arcs concatenate around the original
primitive origin cusp, without omitting or repeating a triangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead CyclicReroot WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

variable {t : FiniteTree} (D : DevelopingRealization (.inl t))
local notation "Γ" => actualGroup D.atlas D.holonomy

def finiteOriginObservedInterval (F : PSL2) (y : ℝ) (hy : 0 < y) (a b : ℝ) :
    Set (OrbitSurface Γ) := finiteOriginObservedPoint D F y hy '' Icc a b

private theorem observed_interval_union (F : PSL2) (y : ℝ) (hy : 0 < y)
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    finiteOriginObservedInterval D F y hy a b ∪ finiteOriginObservedInterval D F y hy b c =
      finiteOriginObservedInterval D F y hy a c := by
  unfold finiteOriginObservedInterval
  rw [←Set.image_union, Icc_union_Icc_eq_Icc hab hbc]

private theorem inverse_origin_corner_transport {A B g : PSL2} {r : ℝ}
    (h : A⁻¹ * g * B = originHorizontalTranslation r) :
    B⁻¹ * g⁻¹ * A = originHorizontalTranslation (-r) := by
  rw [originHorizontalTranslation_neg,←h]
  group

private theorem composite_origin_corner_transport {A B C g : PSL2} {r s : ℝ}
    (h₀ : A⁻¹ * g * B = originHorizontalTranslation r)
    (h₁ : B⁻¹ * C = originHorizontalTranslation s) :
    A⁻¹ * g * C = originHorizontalTranslation (r+s) := by
  calc
    A⁻¹ * g * C = (A⁻¹ * g * B) * (B⁻¹ * C) := by group
    _ = _ := by rw [h₀,h₁,originHorizontalTranslation_add]

private theorem observed_interval_transport (A B : PSL2) (g : Deck Γ) (r : ℝ)
    (h : A⁻¹ * (g : PSL2) * B = originHorizontalTranslation r)
    (y : ℝ) (hy : 0 < y) (a b : ℝ) :
    finiteOriginObservedInterval D B y hy a b =
      finiteOriginObservedInterval D A y hy (a+r) (b+r) := by
  have hE : (g : PSL2) * B = A * originHorizontalTranslation r := by
    rw [←h]
    group
  have hp (x : ℝ) : finiteOriginObservedPoint D B y hy x =
      finiteOriginObservedPoint D A y hy (x+r) := by
    unfold finiteOriginObservedPoint
    calc
      _ = projection Γ ((g : PSL2) • (B • finiteOriginHorizontal y hy x)) :=
        (projection_smul Γ g _).symm
      _ = _ := by
        rw [←mul_smul,hE,mul_smul,originHorizontalTranslation_smul]
        congr 2
        apply UpperHalfPlane.ext_re_im
        · rw [UpperHalfPlane.vadd_re]
          exact add_comm _ _
        · exact UpperHalfPlane.vadd_im _ _
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x+r,⟨add_le_add_left hx.1 r,add_le_add_left hx.2 r⟩,(hp x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x-r,⟨by linarith [hx.1],by linarith [hx.2]⟩,
      (hp (x-r)).trans (congrArg _ (by ring))⟩

private theorem observed_interval_same_lift (A B : PSL2) (r : ℝ)
    (h : A⁻¹ * B = originHorizontalTranslation r)
    (y : ℝ) (hy : 0 < y) (b : ℝ) :
    finiteOriginObservedInterval D B y hy 0 b =
      finiteOriginObservedInterval D A y hy r (r+b) := by
  have he : A⁻¹ * ((1 : Deck Γ) : PSL2) * B = originHorizontalTranslation r := by
    simpa only [Subgroup.coe_one,mul_one] using h
  simpa only [zero_add,add_comm b r] using observed_interval_transport D A B 1 r he y hy 0 b

private theorem observed_interval_deck_lift (A B : PSL2) (g : Deck Γ) (r : ℝ)
    (h : A⁻¹ * (g : PSL2) * B = originHorizontalTranslation r)
    (y : ℝ) (hy : 0 < y) (b : ℝ) :
    finiteOriginObservedInterval D B y hy 0 b =
      finiteOriginObservedInterval D A y hy r (r+b) := by
  simpa only [zero_add,add_comm b r] using observed_interval_transport D A B g r h y hy 0 b

def finiteOriginSubtreeObservedArcs (p : List Bool) (y : ℝ) (hy : 0 < y) :
    Set (OrbitSurface Γ) :=
  ⋃ v : Vertex (.inl t), ⋃ (_ : finiteOriginDescendant p v), finiteOriginObservedPiece D v y hy

private theorem finite_origin_observed_subtree_partition (p : List Bool)
    (v : Vertex (.inl t)) (hv : v.val = some p) (y : ℝ) (hy : 0 < y) :
    finiteOriginSubtreeObservedArcs D p y hy = finiteOriginObservedPiece D v y hy ∪
      finiteOriginSubtreeObservedArcs D (p++[false]) y hy ∪
      finiteOriginSubtreeObservedArcs D (p++[true]) y hy := by
  unfold finiteOriginSubtreeObservedArcs
  ext z
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨w,hw,hz⟩
    obtain rfl | h | h := (origin_descendant_partition p v w hv).mp hw
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr ⟨w,h,hz⟩)
    · exact Or.inr ⟨w,h,hz⟩
  · rintro ((hz | ⟨w,h,hz⟩) | ⟨w,h,hz⟩)
    · exact ⟨v,(origin_descendant_partition p v v hv).mpr (Or.inl rfl),hz⟩
    · exact ⟨w,(origin_descendant_partition p v w hv).mpr (Or.inr (Or.inl h)),hz⟩
    · exact ⟨w,(origin_descendant_partition p v w hv).mpr (Or.inr (Or.inr h)),hz⟩

variable {s : StrictFiniteTree 0} [Fintype (Vertex (.inl s.val))]
  (D₀ : DevelopingRealization (.inl s.val))
local notation "F" => finiteRawOriginCornerFrame D₀.atlas
local notation "q" => finiteRawOriginCornerWidth
local notation "J" => finiteOriginObservedInterval D₀
local notation "W" => finiteRawOriginSubtreeMass s.val

omit [Fintype (Vertex (.inl s.val))] in
private theorem finite_origin_leaf_fold_in_deck (v : Vertex (.inl s.val))
    (h : IsLeaf (.inl s.val) v) :
    ∃ g : Deck (actualGroup D₀.atlas D₀.holonomy), (g : PSL2) = foldGenerator D₀.atlas v := by
  exact ⟨⟨_,Subgroup.subset_closure ⟨v,h,rfl⟩⟩,rfl⟩

omit [Fintype (Vertex (.inl s.val))] in
theorem actual_finite_origin_leaf_arcs (v : Vertex (.inl s.val)) (h : IsLeaf (.inl s.val) v)
    (y : ℝ) (hy : 0 < y) :
    finiteOriginObservedPiece D₀ v y hy = J (F v 0) y hy 0 (vertexOriginLength (.inl s.val) v) := by
  obtain ⟨g,hg⟩ := finite_origin_leaf_fold_in_deck D₀ v h
  have he := finiteRawOriginCornerFrame_leaf s D₀.atlas v h
  rw [←hg] at he
  have hh : (F v 0)⁻¹ * ((g⁻¹) : PSL2) * F v 1 = originHorizontalTranslation (q v 0) := by
    simpa only [Subgroup.coe_inv,neg_neg,finiteRawOriginCornerWidth] using
      inverse_origin_corner_transport he
  have h₁ := observed_interval_deck_lift D₀ _ _ g⁻¹ _ hh y hy (q v 1)
  rw [finite_raw_origin_leaf_sum s.val v h]
  unfold finiteOriginObservedPiece finiteOriginObservedCorner
  simp only [h,not_true_eq_false,false_and,Set.ofPred_false,union_empty]
  change J (F v 0) y hy 0 (q v 0) ∪ J (F v 1) y hy 0 (q v 1) = _
  rw [h₁,observed_interval_union D₀ _ _ _ _ _ _ (finite_raw_origin_corner_width_pos s v 0).le
    (by linarith only [(finite_raw_origin_corner_width_pos s v 1).le])]

/-- The exact projected union of a finite subtree is one horizontal
interval, measured in the actual first corner frame of its root. -/
theorem actual_finite_origin_subtree_arcs (T : AngleTree) (p : List Bool) (a : ℝ)
    (hp : ValidAddress (.inl s.val) p) (hTrace : trace (.inl s.val) p = some (.finite T, a))
    (y : ℝ) (hy : 0 < y) :
    finiteOriginSubtreeObservedArcs D₀ p y hy =
      J (F (addressVertex (.inl s.val) p hp) 0) y hy 0 (W p) := by
  induction T generalizing p a with
  | nil =>
    let v := addressVertex (.inl s.val) p hp
    have hLeaf : IsLeaf (.inl s.val) v := by
      simp [IsLeaf,vertexAngles,v,addressVertex,hTrace,nodeAngles]
    rw [finite_raw_origin_subtree_mass_leaf s.val p hp hLeaf]
    rw [←actual_finite_origin_leaf_arcs D₀ v hLeaf y hy]
    unfold finiteOriginSubtreeObservedArcs
    simp only [finite_origin_descendant_leaf_eq s.val p hp hLeaf]
    ext z
    simp [v]
  | node ab L R ihL ihR =>
    let v := addressVertex (.inl s.val) p hp
    let pL := p++[false]
    let pR := p++[true]
    have hL : trace (.inl s.val) pL = some (.finite L,a+leftLabelIncrement ab.1 ab.2) := by
      simp [pL,FirstCut.trace_append_one,hTrace,nextState]
    have hR : trace (.inl s.val) pR = some (.finite R,a+rightLabelIncrement ab.1 ab.2) := by
      simp [pR,FirstCut.trace_append_one,hTrace,nextState]
    have hpL : ValidAddress (.inl s.val) pL := by simp [ValidAddress,hL]
    have hpR : ValidAddress (.inl s.val) pR := by simp [ValidAddress,hR]
    let vL := addressVertex (.inl s.val) pL hpL
    let vR := addressVertex (.inl s.val) pR hpR
    have heL : Paired (.inl s.val) v 1 vL 0 :=
      Or.inl ⟨rfl,pL,rfl,Or.inr ⟨p,false,rfl,rfl,rfl⟩⟩
    have heR : Paired (.inl s.val) v 2 vR 0 :=
      Or.inl ⟨rfl,pR,rfl,Or.inr ⟨p,true,rfl,rfl,rfl⟩⟩
    have hCubic : ¬IsLeaf (.inl s.val) v := by
      simp [IsLeaf,vertexAngles,v,addressVertex,hTrace,nodeAngles]
    have hS : W p = q v 0 + W pR + q v 2 + W pL + q v 1 := by
      rw [finite_raw_origin_subtree_mass_split s.val p v rfl,finite_raw_origin_cubic_sum s v hCubic]
      dsimp only [pL,pR]
      ring
    obtain ⟨hL₀,hL₁⟩ := finiteRawOriginCornerFrame_seam s D₀.atlas v vL 1 0 heL
    obtain ⟨hR₀,hR₁⟩ := finiteRawOriginCornerFrame_seam s D₀.atlas v vR 2 0 heR
    obtain ⟨wR,_,hWR⟩ := finite_origin_subtree_period s D₀.atlas R pR _ hpR hR
    let eR := finiteOriginFoldWords D₀ wR
    have hWhole : (F v 2)⁻¹ * (eR : PSL2) * F v 0 =
        originHorizontalTranslation (-(W pR + q v 0)) := by
      rw [finiteOriginFoldWords_coe]
      exact finite_origin_subtree_across_seam _ _ _ _ _ _ _ _ hR₀ hR₁ hWR
    have hiR : (F v 0)⁻¹ * ((eR⁻¹) : PSL2) * F v 2 =
        originHorizontalTranslation (q v 0 + W pR) := by
      simpa only [Subgroup.coe_inv,neg_neg,add_comm (W pR)] using
        inverse_origin_corner_transport hWhole
    have hiL : (F v 0)⁻¹ * ((eR⁻¹) : PSL2) * F vL 0 =
        originHorizontalTranslation (q v 0 + W pR + q v 2) :=
      composite_origin_corner_transport hiR hL₁
    obtain ⟨w,_,hW⟩ := finite_origin_subtree_period s D₀.atlas (.node ab L R) p a hp hTrace
    let e := finiteOriginFoldWords D₀ w
    have hEnd : (F v 0)⁻¹ * ((e⁻¹) : PSL2) * F v 1 =
        originHorizontalTranslation (q v 0 + W pR + q v 2 + W pL) := by
      have he : W p - q v 1 = q v 0 + W pR + q v 2 + W pL := by rw [hS]; ring
      rw [←he]
      simpa only [Subgroup.coe_inv,finiteOriginFoldWords_coe,e,neg_neg,v] using
        inverse_origin_corner_transport hW
    have h₀R := observed_interval_same_lift D₀ _ _ (q v 0) hR₁ y hy (W pR)
    have h₀₂ := observed_interval_deck_lift D₀ _ _ eR⁻¹ _ hiR y hy (q v 2)
    have h₀L := observed_interval_deck_lift D₀ _ _ eR⁻¹ _ hiL y hy (W pL)
    have h₀₁ := observed_interval_deck_lift D₀ _ _ e⁻¹ _ hEnd y hy (q v 1)
    rw [finite_origin_observed_subtree_partition D₀ p v rfl,
      ihL pL _ hpL hL,ihR pR _ hpR hR,hS]
    unfold finiteOriginObservedPiece finiteOriginObservedCorner
    simp only [hCubic,not_false_eq_true,true_and,Set.ofPred_mem_eq]
    change J (F v 0) y hy 0 (q v 0) ∪ J (F v 1) y hy 0 (q v 1) ∪
      J (F v 2) y hy 0 (q v 2) ∪ J (F vL 0) y hy 0 (W pL) ∪
      J (F vR 0) y hy 0 (W pR) = _
    rw [h₀₁,h₀₂,h₀L,h₀R]
    let A := q v 0
    let B := A + W pR
    let C := B + q v 2
    let E := C + W pL
    let U := E + q v 1
    have hA : 0 ≤ A := (finite_raw_origin_corner_width_pos s v 0).le
    have hB : A ≤ B := le_add_of_nonneg_right (finite_raw_origin_subtree_mass_nonneg s pR)
    have hC : B ≤ C := le_add_of_nonneg_right (finite_raw_origin_corner_width_pos s v 2).le
    have hE : C ≤ E := le_add_of_nonneg_right (finite_raw_origin_subtree_mass_nonneg s pL)
    have hU : E ≤ U := le_add_of_nonneg_right (finite_raw_origin_corner_width_pos s v 1).le
    change J (F v 0) y hy 0 A ∪ J (F v 0) y hy E U ∪ J (F v 0) y hy B C ∪
      J (F v 0) y hy C E ∪ J (F v 0) y hy A B = J (F v 0) y hy 0 U
    calc
      _ = ((J (F v 0) y hy 0 A ∪ J (F v 0) y hy A B) ∪
        J (F v 0) y hy B C ∪ J (F v 0) y hy C E) ∪ J (F v 0) y hy E U := by ac_rfl
      _ = _ := by
        rw [observed_interval_union D₀ _ _ _ _ _ _ hA hB,
          observed_interval_union D₀ _ _ _ _ _ _ (hA.trans hB) hC,
          observed_interval_union D₀ _ _ _ _ _ _ ((hA.trans hB).trans hC) hE,
          observed_interval_union D₀ _ _ _ _ _ _ (((hA.trans hB).trans hC).trans hE) hU]

theorem actual_finite_origin_all_arcs (y : ℝ) (hy : 0 < y) :
    (⋃ v : Vertex (.inl s.val), finiteOriginObservedPiece D₀ v y hy) =
      J (F (rootVertex (.inl s.val)) 0) y hy 0 (finiteOriginScale s.val) := by
  let r := rootVertex (.inl s.val)
  let T := decode s.val.1 s.val.2
  have hTrace : trace (.inl s.val) [] = some (.finite T,0) := rfl
  have hp : ValidAddress (.inl s.val) [] := by simp [ValidAddress,hTrace]
  let v := addressVertex (.inl s.val) [] hp
  have hr : IsLeaf (.inl s.val) r := rfl
  have he : Paired (.inl s.val) r 0 v 0 := Or.inl ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have hPart : (⋃ v : Vertex (.inl s.val), finiteOriginObservedPiece D₀ v y hy) =
      finiteOriginObservedPiece D₀ r y hy ∪ finiteOriginSubtreeObservedArcs D₀ [] y hy := by
    unfold finiteOriginSubtreeObservedArcs
    ext z
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨w,hz⟩
      cases hw : w.val with
      | none => exact Or.inl ((show w = r from Subtype.ext hw) ▸ hz)
      | some p => exact Or.inr ⟨w,⟨p,by simpa using hw⟩,hz⟩
    · rintro (h | ⟨w,_,h⟩)
      · exact ⟨r,h⟩
      · exact ⟨w,h⟩
  rw [hPart,actual_finite_origin_subtree_arcs D₀ T [] 0 hp hTrace y hy,
    actual_finite_origin_leaf_arcs D₀ r hr y hy,finite_origin_scale_eq_root_add_subtree]
  obtain ⟨g,hg⟩ := finite_origin_leaf_fold_in_deck D₀ r hr
  have hFold := finiteRawOriginCornerFrame_leaf s D₀.atlas r hr
  rw [←hg] at hFold
  have hh : (F r 0)⁻¹ * ((g⁻¹) : PSL2) * F r 1 = originHorizontalTranslation (q r 0) := by
    simpa only [Subgroup.coe_inv,neg_neg,finiteRawOriginCornerWidth] using
      inverse_origin_corner_transport hFold
  have hSeam := (finiteRawOriginCornerFrame_seam s D₀.atlas r v 0 0 he).2
  have hTransport : (F r 0)⁻¹ * ((g⁻¹) : PSL2) * F v 0 =
      originHorizontalTranslation (vertexOriginLength (.inl s.val) r) := by
    rw [finite_raw_origin_leaf_sum s.val r hr]
    exact composite_origin_corner_transport hh hSeam
  rw [observed_interval_deck_lift D₀ _ _ g⁻¹ _ hTransport y hy (W []),
    observed_interval_union D₀ _ _ _ _ _ _ (finite_origin_vertex_width_pos s r).le
      (le_add_of_nonneg_right (finite_raw_origin_subtree_mass_nonneg s []))]

end WP.V5.Brownian.BC.FiniteForestGeometry
