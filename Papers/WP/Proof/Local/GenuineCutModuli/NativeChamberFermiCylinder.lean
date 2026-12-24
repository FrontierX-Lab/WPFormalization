import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualCallerBandFibres
import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualNativeCollarsDisjoint
import Papers.WP.Proof.Topology.ActualMarkedCoreCircleLabels

/-! The real physical longitudinal coordinate of an original boundary lift
descends to a Fermi cylinder in the quotient of the same actual child. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
  (z : ℍ) (hz : z ∈ cutOpen Γ F)
  (i : BoundaryCutLift Γ F z)

local notation "D" => pieceGroup Γ F z
local notation "ell" => Classes.length Γ i.val.1.val
local notation "E" => actualCutLiftFermiChart Γ i.val.1.val i.val.2
local notation "w" => Real.arsinh (1 / Real.sinh (ell / 2))

include hs hd hz in
private theorem nativeFermi_period (n : ℤ) (r s : ℝ) :
    OrbitSurface.projection D ((E).symm (r,s + (n : ℝ))) =
      OrbitSurface.projection D ((E).symm (r,s)) := by
  let a : D := ⟨cutLiftGenerator Γ i.val.1.val i.val.2,
    cutLiftGenerator_mem_pieceGroup Γ F hs hd z hz i.val.1.val i.val.1.property i.val.2 i.property⟩
  have ha : (a ^ n) • (E).symm (r,s) = (E).symm (r,s + (n : ℝ)) := by
    apply (E).injective
    change (E) ((cutLiftGenerator Γ i.val.1.val i.val.2 : SL(2, ℝ)) ^ n • (E).symm (r,s)) =
      (E) ((E).symm (r,s + (n : ℝ)))
    rw [actualCutLiftFermiChart_zpow, (E).apply_symm_apply, (E).apply_symm_apply]
  rw [← ha, OrbitSurface.projection_smul]

/-- The actual native Fermi cylinder, with angular period the actual physical length. -/
def nativeChamberFermiCylinder (p : ℝ × AddCircle ell) : OrbitSurface D :=
  OrbitSurface.projection D
    ((E).symm (p.1, (QuotientAddGroup.mk_surjective p.2).choose / ell))

include hs hd hz in
theorem nativeChamberFermiCylinder_apply (r s : ℝ) :
    nativeChamberFermiCylinder Γ F z i (r,(s : AddCircle ell)) =
      OrbitSurface.projection D ((E).symm (r,s / ell)) := by
  let t := (QuotientAddGroup.mk_surjective (s : AddCircle ell)).choose
  have ht : (t : AddCircle ell) = (s : AddCircle ell) :=
    (QuotientAddGroup.mk_surjective (s : AddCircle ell)).choose_spec
  have ht0 : ((t - s : ℝ) : AddCircle ell) = 0 := by
    rw [AddCircle.coe_sub, ht, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff ell).mp ht0
  have hell : 0 < ell := (Classes.representative Γ i.val.1.val).period_pos
  have he : t / ell = s / ell + (n : ℝ) := by
    rw [zsmul_eq_mul] at hn
    apply (div_eq_iff hell.ne').mpr
    calc
      t = (s / ell) * ell + (n : ℝ) * ell := by
        rw [div_mul_cancel₀ _ hell.ne']
        linarith
      _ = (s / ell + (n : ℝ)) * ell := by ring
  change OrbitSurface.projection D ((E).symm (r,t / ell)) = _
  rw [he, nativeFermi_period Γ F hs hd z hz i]

include hs hd hz

theorem nativeChamberFermiCylinder_continuous : Continuous
    (nativeChamberFermiCylinder Γ F z i) := by
  let q : ℝ × ℝ → ℝ × AddCircle ell :=
    Prod.map id ((↑) : ℝ → AddCircle ell)
  have hq : IsQuotientMap q := by
    apply ((Homeomorph.refl ℝ).isOpenMap.prodMap QuotientAddGroup.isOpenMap_coe).isQuotientMap
    · exact continuous_id.prodMap (AddCircle.continuous_mk' ell)
    · exact surjective_id.prodMap QuotientAddGroup.mk_surjective
  apply hq.continuous_iff.mpr
  have hEq : nativeChamberFermiCylinder Γ F z i ∘ q =
      (fun p : ℝ × ℝ => OrbitSurface.projection D ((E).symm (p.1,p.2 / ell))) :=
    funext (fun p => nativeChamberFermiCylinder_apply Γ F hs hd z hz i p.1 p.2)
  rw [hEq]
  exact (OrbitSurface.continuous_projection D).comp
    ((E).symm.continuous.comp (continuous_fst.prodMk (continuous_snd.div_const ell)))

theorem nativeChamberFermiCylinder_band_injOn (R : ℝ) (hR : R < w) :
    InjOn (nativeChamberFermiCylinder Γ F z i) {p | |p.1| ≤ R} := by
  rintro ⟨r,a⟩ hr ⟨u,b⟩ hu he
  have hell : 0 < ell := (Classes.representative Γ i.val.1.val).period_pos
  let : Fact (0 < ell) := ⟨hell⟩
  obtain ⟨s,hs₀,rfl⟩ := AddCircle.eq_coe_Ico a
  obtain ⟨t,ht₀,rfl⟩ := AddCircle.eq_coe_Ico b
  have hs₁ : s / ell ∈ Ico 0 1 :=
    ⟨div_nonneg hs₀.1 hell.le, (div_lt_one hell).mpr hs₀.2⟩
  have ht₁ : t / ell ∈ Ico 0 1 :=
    ⟨div_nonneg ht₀.1 hell.le, (div_lt_one hell).mpr ht₀.2⟩
  rw [nativeChamberFermiCylinder_apply Γ F hs hd z hz i,
    nativeChamberFermiCylinder_apply Γ F hs hd z hz i] at he
  have hp := actual_child_lift_closed_cell_projection_inj Γ F z i.val.1.val i.val.2
    (hs _ i.val.1.property) (-R) R
    (fun a ha => (abs_le.mpr ha).trans_lt hR)
    ⟨(r,s / ell), ⟨abs_le.mp hr,hs₁⟩, rfl⟩
    ⟨(u,t / ell), ⟨abs_le.mp hu,ht₁⟩, rfl⟩ he
  have hcoords : (r,s / ell) = (u,t / ell) := (E).symm.injective hp
  have hrad : r = u := congrArg Prod.fst hcoords
  have hangle : s / ell = t / ell := congrArg Prod.snd hcoords
  exact Prod.ext hrad (congrArg (fun a : ℝ => (a : AddCircle ell))
    ((div_left_inj' hell.ne').mp hangle))

theorem nativeChamberFermiCylinder_image_radialSet (S : Set ℝ) :
    nativeChamberFermiCylinder Γ F z i '' {p | p.1 ∈ S} =
      OrbitSurface.projection D '' ((E).symm '' {q : ClassicalTargets.Plane | q.1 ∈ S}) := by
  have hell : 0 < ell := (Classes.representative Γ i.val.1.val).period_pos
  apply Subset.antisymm
  · rintro x ⟨⟨r,a⟩,hr,rfl⟩
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [nativeChamberFermiCylinder_apply Γ F hs hd z hz i]
    exact ⟨_,⟨(r,t / ell),hr,rfl⟩,rfl⟩
  · rintro x ⟨_,⟨⟨r,t⟩,ht,rfl⟩,rfl⟩
    refine ⟨(r,((t * ell : ℝ) : AddCircle ell)),ht,?_⟩
    rw [nativeChamberFermiCylinder_apply Γ F hs hd z hz i,
      mul_div_cancel_right₀ t hell.ne']

end WP.V5.Local.MarkedReference
