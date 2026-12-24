import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPeriod

/-! Transporters of an oriented wall are cyclic right translates of one framed matrix. -/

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

def period (G : Subgroup SL(2, ℝ)) (x : ℝ) :=
  0 < x ∧ shifts G (conjugateAxis (wallFrame U o ho i)) = AddSubgroup.zmultiples x

include hG in
theorem compact_period [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hc : IsClosed U) (hb : LocallyGeodesicBoundary U) (hQ : IsCompact (imageDomain G U)) :
    ∃ x, period o ho i G x := by
  have hp : range (conjugateAxis (wallFrame U o ho i)) ⊆ frontier U :=
    (wallFrame_spec U o ho i).1 ▸ i.property.choose_spec.2
  obtain ⟨x, _, hx, h, _⟩ := boundary_axis_generator G U hG hc hb hQ _ hp
  exact ⟨x, hx.1.2, h⟩

theorem axis_matrix_shift (g : G) (r : ℝ)
    (he : ∀ t, (g : SL(2, ℝ)) • conjugateAxis (wallFrame U o ho i) t =
      conjugateAxis (wallFrame U o ho i) (t + r)) :
    same (matrix o ho i g) (diagonal r) := by
  apply axis_matrix
  intro t
  rw [matrix, mul_smul, mul_smul, inv_smul_eq_iff]
  exact he t

theorem shift_fix {x : ℝ} (hx : period o ho i G x) (k : ℤ) :
    ∃ g : G, move hG g i = i ∧ same (matrix o ho i g) (diagonal (k * x)) := by
  have hh : (k : ℝ) * x ∈ shifts G (conjugateAxis (wallFrame U o ho i)) := by
    rw [hx.2]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [zsmul_eq_mul]⟩
  obtain ⟨g, hg⟩ := hh
  refine ⟨g, Subtype.ext ?_, axis_matrix_shift o ho i g _ hg⟩
  change (fun z : ℍ => (g : SL(2, ℝ)) • z) '' i.val = i.val
  rw [← (wallFrame_spec U o ho i).1, ← range_comp]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (hg t).symm⟩
  rintro ⟨t, rfl⟩
  exact ⟨t - k * x, by simp only [Function.comp_apply, hg, sub_add_cancel]⟩

theorem fix_shift [IsCancelSMul G ℍ] {x : ℝ} (hx : period o ho i G x)
    (g : G) (hg : move hG g i = i) :
    ∃ k : ℤ, same (matrix o ho i g) (diagonal (k * x)) := by
  let P := wallFrame U o ho i
  obtain ⟨r, hr⟩ := shift_of_line_preserved G _ (isometry_conjugateAxis P) g
    (fun t => by
      rw [show range (conjugateAxis P) = i.val from (wallFrame_spec U o ho i).1]
      have h : (g : SL(2, ℝ)) • conjugateAxis P t ∈ (move hG g i).val :=
        ⟨_, start_mem o ho i t, rfl⟩
      rwa [hg] at h)
  have h : r ∈ shifts G (conjugateAxis P) := ⟨g, hr⟩
  rw [show shifts G (conjugateAxis P) = _ from hx.2] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_eq_mul] at hk
  exact ⟨k, hk.symm ▸ axis_matrix_shift o ho i g r hr⟩

theorem same_wall_iff [IsCancelSMul G ℍ] {x : ℝ} (hx : period o ho i G x)
    (g : G) {A : SL(2, ℝ)} (hA : same (matrix o ho i g) A) (s : ℝ) :
    (∃ k : G, move hG k i = move hG g i ∧ returns (matrix o ho i k) s) ↔
      ∃ p : ℤ, returns (slide A (p * x)) s := by
  constructor
  · rintro ⟨k, hk, h⟩
    have hf : move hG (g⁻¹ * k) i = i := by rw [move_mul, hk, move_inv]
    obtain ⟨p, hp⟩ := fix_shift hG o ho i hx _ hf
    have he := hA.mul hp
    rw [← matrix_mul, mul_inv_cancel_left] at he
    exact ⟨p, (he.returns s).mp h⟩
  rintro ⟨p, hp⟩
  obtain ⟨k, hk, he⟩ := shift_fix hG o ho i hx p
  refine ⟨g * k, by rw [move_mul, hk], ?_⟩
  rw [matrix_mul]
  exact ((hA.mul he).returns s).mpr hp

end WP.Geometry.HyperbolicGaps.Normal
