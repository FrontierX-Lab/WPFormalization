import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOriginalDevelopingGroup
import Papers.WP.Proof.Local.WeilPetersson.ActualParabolicOrientation
import Papers.WP.Proof.Local.GenuineCutModuli.ParabolicFrameOrientation
import Papers.WP.Proof.Spectral.Funnel.PeripheralClasses.ConjugatePeripheralSystem
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

/-! The explicit original group conjugacy preserves the positive primitive
orientation at the retained folds and at the complementary origin cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Stage1.CuspFourier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Spectral.MixedPeripheralProof
open WP.V5.Spectral.ConjugateExponentProof

namespace WP.V5.Brownian.BC

private theorem original_positive_inv_conj_impossible
    {a b d : PSL2} (ha : PositiveParabolicPSL a) (hb : PositiveParabolicPSL b)
    (he : a = d * b⁻¹ * d⁻¹) : False := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨D,rfl⟩ := QuotientGroup.mk_surjective d
  obtain ⟨P,hP⟩ := positiveParabolicPSL_unit_frame A ha
  obtain ⟨Q,hQ⟩ := positiveParabolicPSL_unit_frame B hb
  have hN := signed_parabolic_frame_inverse Q B 1 hQ
  have hE : (QuotientGroup.mk A : PSL2) = QuotientGroup.mk (D*B⁻¹*D⁻¹) := by
    simpa only [QuotientGroup.mk_mul,QuotientGroup.mk_inv] using he
  rcases sl_mk_eq_sign _ _ hE with h | h
  · have hh := signed_parabolic_frames_conjugate_same_sign Q P B⁻¹ A D (-1) 1
      (by norm_num) hN hP h
    norm_num at hh
  · have hp : inFrame P (-A) = unipotent 1 ∨ inFrame P (-A) = -unipotent 1 := by
      have hn : inFrame P (-A) = -(inFrame P A) := by simp only [inFrame,mul_neg,neg_mul]
      rcases hP with hP | hP
      · exact Or.inr (by rw [hn,hP])
      · exact Or.inl (by rw [hn,hP,neg_neg])
    have hh := signed_parabolic_frames_conjugate_same_sign Q P B⁻¹ (-A) D (-1) 1
      (by norm_num) hN hp (by rw [h,neg_neg])
    norm_num at hh

private theorem labelled_peripheral_positive {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) (j : Fin n) :
    PositiveParabolicPSL (S.peripheral.generator j : PSL2) := by
  rw [S.generator_eq,←S.lift.projects]
  exact positiveParabolicPSL_of_unit_frame _ _
    (atlas_generator_signed_frame S.lift.group S.atlas (S.labels j))

private theorem original_parabolic_signed_label {Δ : SurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Δ n) (a : Deck Δ) (ha : IsPrimitiveDeck Δ a)
    (hb : IsParabolicPSL (a : PSL2)) :
    ∃ (j : Fin n) (b : Deck Δ),
      a = b * P.generator j * b⁻¹ ∨ a = b * (P.generator j)⁻¹ * b⁻¹ := by
  obtain ⟨j,b,l,_,hl⟩ := (P.complete a).mp hb
  have he : a = (b * P.generator j * b⁻¹)^l :=
    hl.trans (map_zpow (MulAut.conj b) (P.generator j) l)
  rcases primitive_zpow_exponent _ _ ha.1 ha.2 l he with h | h
  · exact ⟨j,b,Or.inl (by simpa only [h,zpow_one] using hl)⟩
  · exact ⟨j,b,Or.inr (by simpa only [h,zpow_neg_one] using hl)⟩

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Null" => ActualOriginNullFanCell S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ ⊤

private abbrev genusZeroAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)

local notation "FiniteArea" => finiteAreaProp S
local notation "GenusZeroArea" => genusZeroAreaProp S

set_option maxHeartbeats 1500000 in
-- The folded labels are recovered through the original literal finite carrier, before comparing complements.
/-- The same explicit conjugator that matches all retained folds sends the
original distinguished origin to the finite realization's distinguished
origin, preserving its positive primitive conjugacy class. -/
theorem actual_origin_decoded_finite_realization_origin_peripheral
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let C := actualOriginDevelopingRootChange S i root
    ∀ R : FiniteRealization t.val,
      let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
      ∃ d : Deck Λ, C * (S.peripheral.generator i : PSL2) * C⁻¹ =
        (d : PSL2) * (R.cusps.peripheral.generator (Fin.last (t.val.1.numLeaves+1)) : PSL2) *
          (d : PSL2)⁻¹ := by
  intro t C R Λ
  let n₀ := t.val.1.numLeaves
  let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
  let Q := R.cusps.peripheral
  let o : Fin (n₀+2) := Fin.last (n₀+1)
  have hG := (actual_origin_decoded_finite_realization_group S i hn hf hArea h root R).symm
  let T := conjugateDeckEquiv Δ Λ C hG
  let P := conjugatePeripheralSystem S.peripheral C hG
  have hC (j : Fin n) : (P.generator j : PSL2) = C * (S.peripheral.generator j : PSL2) * C⁻¹ := rfl
  have hOrigFold := (actual_origin_decoded_holonomy_eq_original_deck S i hn hf hArea h root
    R.geometry.atlas).2
  have hFold (r : Fin (n₀+1)) :
      ∃ (u : Null) (d : Deck Λ), Q.generator r.castSucc =
        d * P.generator u.1 * d⁻¹ := by
    let v := (R.leafLabels r).val
    have hv : vertexAngles (.inl t.val) v = none := (R.leafLabels r).property
    have hV := actual_origin_decoded_vertex_angles_eq_physical S i hn hf hArea h root v
    change vertexAngles (.inl t.val) v =
      match E v with
      | .inl p => some (actualOriginPositiveCellAngles S i p
          (actualOriginParentSide S i hn hf hArea h root p))
      | .inr _ => none at hV
    have hNull : ∃ u : Null, E v = (.inr u : Cell) := by
      cases hE : E v with
      | inl p => simp [hE,hv] at hV
      | inr u => exact ⟨u,rfl⟩
    obtain ⟨u,hu⟩ := hNull
    obtain ⟨g,hg⟩ := hOrigFold u
    have hVE : E.symm (.inr u) = v := by rw [←hu,Equiv.symm_apply_apply]
    rw [hVE] at hg
    change foldGenerator R.geometry.atlas v =
      C * ((g : PSL2) * (S.peripheral.generator u.1 : PSL2) * (g : PSL2)⁻¹) * C⁻¹ at hg
    have hGen : (Q.generator r.castSucc : PSL2) =
        foldGenerator R.geometry.atlas v := R.leaf_generator r
    refine ⟨u,T g,Subtype.ext ?_⟩
    change (Q.generator r.castSucc : PSL2) =
      ((T g : Deck Λ) : PSL2) * (P.generator u.1 : PSL2) * (((T g : Deck Λ) : PSL2))⁻¹
    rw [hGen,hg,hC]
    change _ = (C * (g : PSL2) * C⁻¹) *
      (C * (S.peripheral.generator u.1 : PSL2) * C⁻¹) * (C * (g : PSL2) * C⁻¹)⁻¹
    group
  obtain ⟨j,d,hMatch⟩ := original_parabolic_signed_label Q (P.generator i)
    (P.primitive i) (P.parabolic i)
  have hLast : j = o := by
    by_contra hj
    have hLt : j.val < n₀+1 := by
      have hn := j.isLt
      have hne : j.val ≠ n₀+1 := fun e => hj (Fin.ext e)
      omega
    let r : Fin (n₀+1) := ⟨j.val,hLt⟩
    have he : r.castSucc = j := Fin.ext rfl
    obtain ⟨u,d',hU⟩ := hFold r
    rw [he] at hU
    have hNe : (u.1 : Fin n) ≠ i := u.1.property
    apply P.distinct u.1 i hNe
    refine ⟨d*d',?_⟩
    rcases hMatch with hMatch | hMatch
    · left
      rw [hMatch,hU]
      group
    · right
      rw [hMatch,hU]
      group
  refine ⟨d,?_⟩
  change _ = (d : PSL2) * (Q.generator o : PSL2) * (d : PSL2)⁻¹
  rw [←hC]
  rcases hMatch with he | he
  · rw [←hLast]
    exact congrArg Subtype.val he
  · have hp : PositiveParabolicPSL (P.generator i : PSL2) := by
      rw [hC]
      exact (positiveParabolicPSL_iff_of_conj
        (isConj_iff.mpr ⟨C,rfl⟩)).mp (labelled_peripheral_positive S i)
    have hq : PositiveParabolicPSL (Q.generator j : PSL2) :=
      labelled_peripheral_positive R.cusps j
    exact (original_positive_inv_conj_impossible hp hq (congrArg Subtype.val he)).elim

private theorem original_retained_decodes_to_leaf
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root u : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    IsLeaf (.inl t.val) (E.symm (.inr u)) := by
  intro t E
  let v := E.symm (.inr u)
  have he : E v = (.inr u : Cell) := Equiv.apply_symm_apply E _
  have hv := actual_origin_decoded_vertex_angles_eq_physical S i hn hf hArea h root v
  change vertexAngles (.inl t.val) v =
    match E v with
    | .inl p => some (actualOriginPositiveCellAngles S i p
        (actualOriginParentSide S i hn hf hArea h root p))
    | .inr _ => none at hv
  rw [he] at hv
  exact hv

/-- The original retained cusp is assigned to its corresponding literal
folded label in the decoded finite realization. -/
def actualOriginDecodedRetainedLabel
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    FiniteRealization t.val → Null → Fin (t.val.1.numLeaves+1) :=
  fun R u =>
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    R.leafLabels.symm ⟨E.symm (.inr u),original_retained_decodes_to_leaf S i hn hf hArea h root u⟩

/-- Reading the original retained label gives its exactly matched physical
vertex, with no ambiguity in the finite realization's cusp label. -/
theorem actual_origin_decoded_retained_label_vertex
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    ∀ (R : FiniteRealization t.val) (u : Null),
      (R.leafLabels (actualOriginDecodedRetainedLabel S i hn hf hArea h root R u)).val =
        E.symm (.inr u) := by
  intro t E R u
  exact congrArg Subtype.val (R.leafLabels.apply_symm_apply
    ⟨E.symm (.inr u),original_retained_decodes_to_leaf S i hn hf hArea h root u⟩)

/-- The prescribed old root has the original finite realization's root label zero. -/
theorem actual_origin_decoded_retained_root_label
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    ∀ R : FiniteRealization t.val,
      actualOriginDecodedRetainedLabel S i hn hf hArea h root R root = 0 := by
  intro t R
  apply R.leafLabels.injective
  apply Subtype.ext
  rw [actual_origin_decoded_retained_label_vertex,R.rootLabel]
  let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
  change E.symm (.inr root) = rootVertex (.inl t.val)
  exact E.symm_apply_eq.mpr (actual_origin_decoded_vertex_equiv_root S i hn hf hArea h root).symm

/-- The original retained cusp generator agrees up to an actual target
deck conjugation with the positively oriented decoded cusp generator. -/
theorem actual_origin_decoded_retained_peripheral
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let C := actualOriginDevelopingRootChange S i root
    ∀ (R : FiniteRealization t.val) (u : Null),
      let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
      let j := (actualOriginDecodedRetainedLabel S i hn hf hArea h root R u).castSucc
      ∃ d : Deck Λ, C * (S.peripheral.generator u.1 : PSL2) * C⁻¹ =
        (d : PSL2) * (R.cusps.peripheral.generator j : PSL2) * (d : PSL2)⁻¹ := by
  intro t C R u Λ j
  let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
  let k := actualOriginDecodedRetainedLabel S i hn hf hArea h root R u
  have hG := (actual_origin_decoded_finite_realization_group S i hn hf hArea h root R).symm
  let T := conjugateDeckEquiv Δ Λ C hG
  obtain ⟨g,hg⟩ := (actual_origin_decoded_holonomy_eq_original_deck S i hn hf hArea h root
    R.geometry.atlas).2 u
  have hGen : (R.cusps.peripheral.generator j : PSL2) =
      foldGenerator R.geometry.atlas (E.symm (.inr u)) := by
    have hFK : (R.cusps.peripheral.generator k.castSucc : PSL2) =
        foldGenerator R.geometry.atlas (R.leafLabels k).val := R.leaf_generator k
    have hV : (R.leafLabels k).val = E.symm (.inr u) :=
      actual_origin_decoded_retained_label_vertex S i hn hf hArea h root R u
    exact hFK.trans (congrArg (foldGenerator R.geometry.atlas) hV)
  change foldGenerator R.geometry.atlas (E.symm (.inr u)) =
    C * ((g : PSL2) * (S.peripheral.generator u.1 : PSL2) * (g : PSL2)⁻¹) * C⁻¹ at hg
  refine ⟨(T g)⁻¹,?_⟩
  rw [hGen,hg,Subgroup.coe_inv]
  change _ = (C * (g : PSL2) * C⁻¹)⁻¹ *
    (C * ((g : PSL2) * (S.peripheral.generator u.1 : PSL2) * (g : PSL2)⁻¹) * C⁻¹) *
    ((C * (g : PSL2) * C⁻¹)⁻¹)⁻¹
  group

end WP.V5.Brownian.BC
