import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndChamber

/-! The marked boundary in a genuine chamber cannot run against its inward frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.Axial
open scoped Pointwise
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

variable {n k : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {a : PSLAxis R.val} {c : CutComponent a} (C : SingleChamber P a c k)

local notation "K" => componentStabilizer a c
local notation "Y" i:max => SingleChamber.f C (PeripheralSystem.generator (SingleChamber.Q C) i)
local notation "b" => SingleChamber.j C

open WP.Geometry.HyperbolicCollar

include C in
theorem SingleChamber.exclude (x : K) (Q : SL₂)
    (hq : ∀ z ∈ componentRegion a c, 0 ≤ (Q⁻¹ • z).re)
    (hn : (π₀ Q)⁻¹ * (x.val : PSL2) * π₀ Q = π₀ (diagonal a.period))
    (d : K) : (Y b).val ≠ d.val * x.val⁻¹ * d.val⁻¹ := by
  intro hr
  obtain ⟨F,hF,he⟩ := C.ρ.property.marking
  obtain ⟨U,hU⟩ := forward_frame (C.pos b)
  obtain ⟨T,hT⟩ := QuotientGroup.mk_surjective ((d.val : PSL2) * π₀ Q)
  change π₀ T = (d.val : PSL2) * π₀ Q at hT
  obtain ⟨w,hw⟩ := ConnectedComponents.surjective_coe c
  have hw' : w.val ∈ componentRegion a c := ⟨w,hw,rfl⟩
  have hh : 0 < -a.period := by
    refine cusp_cuff_positive C.Q F hF U T _ hU _ (neg_ne_zero.mpr a.period_pos.ne')
      ?_ (F.symm w.val) ?_
    · intro z
      have hz : (π₀ T)⁻¹ * C.ρ.val.hom (C.Q.generator b) =
          π₀ (diagonal (-a.period)) * (π₀ T)⁻¹ := by
        rw [C.proj,hr,hT,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
          Subgroup.coe_inv,← diagonal_inv,map_inv,← hn]
        group
      rw [he,← diagonal_smul]
      change (π₀ T)⁻¹ • (C.ρ.val.hom (C.Q.generator b) • F z) =
        π₀ (diagonal (-a.period)) • ((π₀ T)⁻¹ • F z)
      rw [← mul_smul,hz,mul_smul]
    intro g
    rw [he,F.apply_symm_apply,C.proj]
    let r := d⁻¹ * C.f g
    have heq : r.val • componentRegion a c = componentRegion a c := r.property
    have hm : (r.val : PSL2) • w.val ∈ componentRegion a c := by
      exact heq ▸ (show (r.val : PSL2) • w.val ∈ r.val • componentRegion a c from
        ⟨w.val,hw',rfl⟩)
    change 0 ≤ ((π₀ T)⁻¹ • (((C.f g).val : PSL2) • w.val)).re
    rw [hT,mul_inv_rev,mul_smul,← mul_smul (d.val : PSL2)⁻¹]
    exact hq _ hm
  exact (neg_pos.mp hh).not_ge a.period_pos.le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
