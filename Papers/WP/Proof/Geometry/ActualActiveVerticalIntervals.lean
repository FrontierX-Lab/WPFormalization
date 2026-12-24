import Papers.WP.Proof.Geometry.ActualFirstVerticalSimpleLoop
import Papers.WP.Proof.Geometry.ActualDescendingReturnHeight
import Papers.WP.Proof.Geometry.ActualReturnHeightMaximum

/-! The deck word of the first return is constant on its entire open
return interval. Compact windows give finiteness above each positive
height. Distinct active intervals are disjoint. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps
open Set MeasureTheory HyperbolicCusps HyperbolicMargulis
open HyperbolicModel HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem compact_rectangle (S : Set ℝ) (hS : IsCompact S)
    (r R : ℝ) (hr : 0 < r) : IsCompact {z : ℍ | z.re ∈ S ∧ z.im ∈ Icc r R} := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let f (p : S × Icc r R) := verticalPoint p.1.val p.2.val (hr.trans_le p.2.property.1)
  have hc : Continuous f := by
    apply continuous_induced_rng.mpr
    have he (p : S × Icc r R) :
        (f p : ℂ) = (p.1.val : ℂ) + (p.2.val : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [f, verticalPoint]
    simp only [Function.comp_def, he]
    fun_prop
  have he : range f = {z : ℍ | z.re ∈ S ∧ z.im ∈ Icc r R} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1.property, p.2.property⟩
    · rintro ⟨hx, hy⟩
      exact ⟨(⟨z.re, hx⟩, ⟨z.im, hy⟩), UpperHalfPlane.ext_re_im rfl rfl⟩
  rw [← he]
  exact isCompact_range hc

omit [DiscreteTopology Γ] in
theorem abs_diagonal_ge (a : Γ) : 2 ≤ |diagonalSum a| := by
  simpa only [Matrix.trace_fin_two, diagonalSum] using abs_trace_ge_two_of_mem Γ a a.property

omit [DiscreteTopology Γ] in
theorem realization (a : Γ) (x : ℝ) (h : 0 < lowerHeight a x) :
    ∃ z : ℍ, z.re = x ∧ (a • z).re = x ∧ (a • z).im < z.im ∧ lowerHeight a x = (a • z).im := by
  have hc : (a : SL(2, ℝ)) 1 0 ≠ 0 := by
    intro he
    simp [lowerHeight, he] at h
  obtain ⟨z, hz, hz', hi⟩ := (lowerHeight_pos_iff hc (abs_diagonal_ge Γ a) x).mp h
  subst x
  exact ⟨z, rfl, hz', hi, lowerHeight_eq hc (abs_diagonal_ge Γ a) z hz' hi⟩

variable (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
  (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1)

include hγ hu in
theorem finite_positive_returns (S : Set ℝ) (hS : IsCompact S) (ε : ℝ) (hε : 0 < ε) :
    {a : Γ | ∃ x ∈ S, ε ≤ lowerHeight a x}.Finite := by
  let K := {z : ℍ | z.re ∈ S ∧ z.im ∈ Icc ε ε⁻¹}
  have hK : IsCompact K := compact_rectangle _ hS _ _ hε
  apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hK).subset
  rintro a ⟨x, hx, he⟩
  obtain ⟨z, hz, ha, hi, heq⟩ := realization Γ a x (hε.trans_le he)
  have hl : ε ≤ (a • z).im := heq ▸ he
  have hh : z.im ≤ ε⁻¹ := by
    have hhi : (a⁻¹ • a • z).im ≠ (a • z).im := by rw [inv_smul_smul]; exact hi.ne'
    have hg := (unitCusp_shift_bound Γ γ hγ hu (a • z) a⁻¹ hhi).1
    rw [inv_smul_smul] at hg
    exact hg.trans (inv_anti₀ hε hl)
  exact ⟨a • z, ⟨z, ⟨hz.symm ▸ hx, hl.trans hi.le, hh⟩, rfl⟩,
    ha.symm ▸ hx, hl, hi.le.trans hh⟩

include hγ hu in
theorem unique_highest_return (x : ℝ) (h : ∃ a : Γ, 0 < lowerHeight a x) :
    ∃! a : Γ, ∀ b : Γ, lowerHeight b x ≤ lowerHeight a x := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨w, hw, hw', hi, _⟩ := realization Γ a x ha
  have hn : ¬verticalInjective Γ x := fun h₀ =>
    hi.ne (congrArg UpperHalfPlane.im (h₀ a a.property w hw hw'))
  obtain ⟨z, hz⟩ := unitCusp_firstVerticalReturn Γ γ hγ hu hn
  obtain ⟨b, hb, hb'⟩ := hz.1.2
  let k := b⁻¹
  have hk : k • (b • z) = z := inv_smul_smul b z
  have hck := (unitCusp_shift_bound Γ γ hγ hu (b • z) k
    (by rw [hk]; exact hb'.ne)).2
  have hval : lowerHeight k x = z.im := by
    have he : (k • (b • z)).re = (b • z).re := by rw [hk, hz.1.1, hb]
    have hl : (k • (b • z)).im < (b • z).im := by rw [hk]; exact hb'
    have hs := lowerHeight_eq hck (abs_diagonal_ge Γ k) (b • z) he hl
    change lowerHeight k (b • z).re = (k • (b • z)).im at hs
    rwa [hk, hb] at hs
  have hmax (c : Γ) : lowerHeight c x ≤ z.im := by
    by_cases hpos : 0 < lowerHeight c x
    · obtain ⟨u, hu₀, hu₁, hu₂, hcu⟩ := realization Γ c x hpos
      rw [hcu]
      exact hz.2 _ ⟨hu₁, c⁻¹, by rwa [inv_smul_smul], by rwa [inv_smul_smul]⟩
    exact (le_of_not_gt hpos).trans z.im_pos.le
  refine ⟨k, fun c => (hmax c).trans_eq hval.symm, ?_⟩
  intro c hc
  have hcz : lowerHeight c x = z.im := le_antisymm (hmax c) (hval.symm.trans_le (hc k))
  obtain ⟨u, hu₀, hu₁, hu₂, hcu⟩ := realization Γ c x (hcz.symm ▸ z.im_pos)
  have hpoint : c • u = z :=
    UpperHalfPlane.ext_re_im (hu₁.trans hz.1.1.symm) (hcu.symm.trans hcz)
  have hupper : u = b • z := by
    have hproj : OrbitSurface.projection Γ u = OrbitSurface.projection Γ (b • z) := by
      rw [OrbitSurface.projection_smul, ← hpoint, OrbitSurface.projection_smul]
    rw [hpoint] at hu₂
    exact upperRay_injective Γ hz ⟨hu₀, hu₂⟩ ⟨hb, hb'⟩ hproj
  rw [hupper] at hpoint
  exact IsCancelSMul.right_cancel c k (b • z) (hpoint.trans hk.symm)

def activeWord (a : Γ) : Prop :=
  ∃ x : ℝ, 0 < lowerHeight a x ∧ ∀ b : Γ, lowerHeight b x ≤ lowerHeight a x

omit [DiscreteTopology Γ] in
theorem lowerHeight_uIcc (a : Γ) {x y : ℝ} (hx : 0 < lowerHeight a x)
    (hy : 0 < lowerHeight a y) : ∀ t ∈ uIcc x y, 0 < lowerHeight a t := by
  have ht := abs_diagonal_ge Γ a
  have hc : (a : SL(2, ℝ)) 1 0 ≠ 0 := by
    intro he
    simp [lowerHeight, he] at hy
  have hp (z : ℝ) : 0 < lowerHeight a z ↔ signedOffset a z ∈ Ioo 0 (smallerMultiplier a) :=
    (lowerHeight_pos_iff hc ht z).trans (descends_iff_offset a z hc ht)
  intro t ht'
  apply (hp t).mpr
  replace hx := (hp x).mp hx
  replace hy := (hp y).mp hy
  rcases mem_uIcc.mp ht' with hs | hs <;>
    simp only [mem_Ioo, signedOffset] at hx hy ⊢ <;>
    split_ifs at hx hy ⊢ <;>
    rcases le_total 0 ((a : SL(2, ℝ)) 1 0) with he | he <;>
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, hs.1, hs.2]

include hγ hu in
theorem activeWord_dominates (a : Γ) (ha : activeWord Γ a) {y : ℝ}
    (hy : 0 < lowerHeight a y) : ∀ b : Γ, lowerHeight b y ≤ lowerHeight a y := by
  obtain ⟨x, hx, hmax⟩ := ha
  exact maximum_identity_on_interval (fun b : Γ => lowerHeight b)
    (fun k => continuous_lowerHeight _ (abs_diagonal_ge Γ k))
    (finite_positive_returns Γ γ hγ hu) (unique_highest_return Γ γ hγ hu) a hmax
    (lowerHeight_uIcc Γ a hx hy)

include hγ hu in
theorem activeWord_disjoint {a b : Γ} (ha : activeWord Γ a) (hb : activeWord Γ b)
    (hne : a ≠ b) :
    Disjoint {t | 0 < lowerHeight a t} {t | 0 < lowerHeight b t} := by
  refine Set.disjoint_left.mpr fun t ht ht' => ?_
  exact hne ((unique_highest_return Γ γ hγ hu t ⟨a, ht⟩).unique
    (activeWord_dominates Γ γ hγ hu a ha ht) (activeWord_dominates Γ γ hγ hu b hb ht'))

end WP.Geometry.HyperbolicGaps
