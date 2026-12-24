import Papers.WP.Proof.Geometry.ActualClosedCuspTails
import Math.Topology.ClosedTailPasting

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology unitInterval

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification

/-- The genuine linear height contraction of the entire closed ray. -/
def cuspHeightContraction (c : ℝ) : C(I × Ici c, Ici c) where
  toFun p := ⟨c + (1 - p.1.val) * (p.2.val - c), by
    have ht := p.1.property.2
    have hh : c ≤ p.2.val := p.2.property
    change c ≤ c + (1 - p.1.val) * (p.2.val - c)
    nlinarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))

@[simp] theorem cuspHeightContraction_zero (c : ℝ) (h : Ici c) :
    cuspHeightContraction c (0, h) = h := by
  apply Subtype.ext
  simp [cuspHeightContraction]

@[simp] theorem cuspHeightContraction_one (c : ℝ) (h : Ici c) :
    (cuspHeightContraction c (1, h)).val = c := by
  simp [cuspHeightContraction]

@[simp] theorem cuspHeightContraction_boundary (c : ℝ) (t : I) :
    cuspHeightContraction c (t, ⟨c, by simp⟩) = ⟨c, by simp⟩ := by
  apply Subtype.ext
  simp [cuspHeightContraction]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
variable (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
variable (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)

local notation "T" => actualClosedTailHomeomorph Γ γ hγ P q hform hq e he hequarter

theorem actualClosedTailHomeomorph_mem (r : AddCircle q × Ici (cuspCutHeight q e)) :
    (T r).val ∈ cuspRegion Γ e γ ↔ cuspCutHeight q e < r.2.val := by
  rw [actualClosedTailHomeomorph_coe]
  exact actualCylinderInclusion_mem_cuspRegion_iff Γ γ hγ P q hform hq e he hequarter.le
    (r.1, r.2.val) ((cuspCutHeight_strictAnti q hq he hequarter).trans_le r.2.property)

/-- A jointly continuous contraction inside the same actual closed cusp. -/
def closedCuspDeformation : C(I × closure (cuspRegion Γ e γ), OrbitSurface Γ) where
  toFun p := (T (((T).symm p.2).1,
    cuspHeightContraction (cuspCutHeight q e) (p.1, ((T).symm p.2).2))).val
  continuous_toFun := by
    apply continuous_subtype_val.comp
    apply (T).continuous.comp
    exact ((continuous_fst.comp (T).symm.continuous).comp continuous_snd).prodMk
      ((cuspHeightContraction (cuspCutHeight q e)).continuous.comp
        (continuous_fst.prodMk
          ((continuous_snd.comp (T).symm.continuous).comp continuous_snd)))

theorem closedCuspDeformation_zero (p : closure (cuspRegion Γ e γ)) :
    closedCuspDeformation Γ γ hγ P q hform hq e he hequarter (0, p) = p.val := by
  change (T (((T).symm p).1, cuspHeightContraction _ (0, ((T).symm p).2))).val = p.val
  rw [cuspHeightContraction_zero]
  exact congrArg Subtype.val ((T).apply_symm_apply p)

theorem closedCuspDeformation_fixed (t : I) (p : closure (cuspRegion Γ e γ))
    (hp : p.val ∉ cuspRegion Γ e γ) :
    closedCuspDeformation Γ γ hγ P q hform hq e he hequarter (t, p) = p.val := by
  have hheight : ((T).symm p).2.val = cuspCutHeight q e := by
    apply le_antisymm _ ((T).symm p).2.property
    by_contra hn
    apply hp
    have hm := (actualClosedTailHomeomorph_mem Γ γ hγ P q hform hq e he hequarter
      ((T).symm p)).mpr (lt_of_not_ge hn)
    simpa only [(T).apply_symm_apply] using hm
  have hh : ((T).symm p).2 = ⟨cuspCutHeight q e, by simp⟩ := Subtype.ext hheight
  change (T (((T).symm p).1, cuspHeightContraction _ (t, ((T).symm p).2))).val = p.val
  rw [hh, cuspHeightContraction_boundary, ← hh]
  exact congrArg Subtype.val ((T).apply_symm_apply p)

theorem closedCuspDeformation_one_notMem (p : closure (cuspRegion Γ e γ)) :
    closedCuspDeformation Γ γ hγ P q hform hq e he hequarter (1, p) ∉ cuspRegion Γ e γ := by
  change (T (((T).symm p).1, cuspHeightContraction _ (1, ((T).symm p).2))).val ∉ _
  rw [actualClosedTailHomeomorph_mem Γ γ hγ P q hform hq e he hequarter]
  simp only [cuspHeightContraction_one, lt_self_iff_false, not_false_eq_true]

theorem closedCuspDeformation_mem_closure (t : I) (p : closure (cuspRegion Γ e γ)) :
    closedCuspDeformation Γ γ hγ P q hform hq e he hequarter (t, p) ∈
      closure (cuspRegion Γ e γ) :=
  (T (((T).symm p).1, cuspHeightContraction _ (t, ((T).symm p).2))).property

/-- The genuine cusp deformation, extended by the identity on the same
ambient surface using a proved continuous closed-set pasting. -/
def singleCuspDeformation : C(I × OrbitSurface Γ, OrbitSurface Γ) :=
  WP.Topology.ClosedTailPasting.deformation (cuspRegion Γ e γ)
    (isOpen_cuspRegion Γ e γ) (closedCuspDeformation Γ γ hγ P q hform hq e he hequarter)
    (closedCuspDeformation_fixed Γ γ hγ P q hform hq e he hequarter)

theorem singleCuspDeformation_zero (p : OrbitSurface Γ) :
    singleCuspDeformation Γ γ hγ P q hform hq e he hequarter (0, p) = p :=
  WP.Topology.ClosedTailPasting.paste_zero _ _
    (closedCuspDeformation_zero Γ γ hγ P q hform hq e he hequarter) p

theorem singleCuspDeformation_fixed (t : I) (p : OrbitSurface Γ)
    (hp : p ∉ cuspRegion Γ e γ) :
    singleCuspDeformation Γ γ hγ P q hform hq e he hequarter (t, p) = p :=
  WP.Topology.ClosedTailPasting.paste_of_notMem _ _
    (closedCuspDeformation_fixed Γ γ hγ P q hform hq e he hequarter) t p hp

theorem singleCuspDeformation_one_notMem (p : OrbitSurface Γ) :
    singleCuspDeformation Γ γ hγ P q hform hq e he hequarter (1, p) ∉ cuspRegion Γ e γ :=
  WP.Topology.ClosedTailPasting.paste_one_notMem _ _
    (closedCuspDeformation_one_notMem Γ γ hγ P q hform hq e he hequarter) p

theorem singleCuspDeformation_preserves_complement (t : I) (p : OrbitSurface Γ)
    (U : Set (OrbitSurface Γ)) (hU : Disjoint (closure (cuspRegion Γ e γ)) U)
    (hp : p ∉ U) :
    singleCuspDeformation Γ γ hγ P q hform hq e he hequarter (t, p) ∉ U := by
  by_cases hc : p ∈ closure (cuspRegion Γ e γ)
  · have hm := closedCuspDeformation_mem_closure Γ γ hγ P q hform hq e he hequarter t ⟨p, hc⟩
    change WP.Topology.ClosedTailPasting.paste _ _ (t, p) ∉ U
    rw [WP.Topology.ClosedTailPasting.paste_of_mem _ _ t p hc]
    exact Set.disjoint_left.mp hU hm
  · rw [singleCuspDeformation_fixed Γ γ hγ P q hform hq e he hequarter t p
      (fun h => hc (subset_closure h))]
    exact hp

end WP.Geometry.HyperbolicCusps
