import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLoopCorners

/-! The central ray arrives strictly between consecutive phases of a named return. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods



theorem balanced.phase {A : SL(2, ℝ)} {s x : ℝ} (h : balanced A s) (ha : neighbors A x)
    {T t : ℝ} (he : A • axis t = fermiPoint T s) : 0 < s - t ∧ s - t < x := by
  have h₀ : fermiPoint 0 s = axis s := by
    apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint,axis]
  have hm : slide A (t-s) • fermiPoint 0 s = fermiPoint T s := by
    rw [h₀,slide,mul_smul,diagonal_axis,add_sub_cancel,he]
  have ht : tau (slide A (t-s)) = 0 := by
    by_contra hne
    exact (h.slides (t-s)).disjoint hne 0 T hm
  have hmono := tau_slide_strict ha.signs
  have h₁ : t-s < 0 := by
    apply hmono.lt_iff_lt.mp
    rw [ht,slide_zero]
    linarith [ha.left]
  have h₂ : -x < t-s := by
    apply hmono.lt_iff_lt.mp
    rw [ht]
    linarith [ha.right]
  constructor <;> linarith

theorem balanced.arrival {g : G} {A : SL(2, ℝ)} {s x T : ℝ}
    (h : balanced A s) (ha : neighbors A x) (hg : same (matrix o ho i g) A)
    (ht : ray o ho i s T ∈ (move hG g i).val) :
    ∃ b, 0 < b ∧ b < x ∧ ray o ho i s T = g • ray o ho i (s-b) 0 := by
  obtain ⟨y,hy,he⟩ := ht
  rw [←(wallFrame_spec U o ho i).1] at hy
  obtain ⟨t,rfl⟩ := hy
  have hm : A • axis t = fermiPoint T s := by
    rw [←hg.applied,matrix,mul_smul,mul_smul,inv_smul_eq_iff]
    exact he
  obtain ⟨h₁,h₂⟩ := h.phase ha hm
  refine ⟨s-t,h₁,h₂,?_⟩
  rw [sub_sub_cancel,ray,ray,show fermiPoint 0 t = axis t by
    apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint,axis]]
  exact he.symm

end WP.Geometry.HyperbolicGaps.Normal
