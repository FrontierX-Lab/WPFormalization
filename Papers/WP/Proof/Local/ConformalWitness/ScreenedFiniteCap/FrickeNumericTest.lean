import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickePSLInvariant
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeSaturation
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel

/-! Joint Borel readout of the superlevel sets of a numeric Fricke test
on the actual embedded group of a varying-length cut piece. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.V5.Local.AreaRootedClasses WP.V5.Local.TupleIntegral WP.External.HyperbolicPacking
open WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity
open WP.V5.Local.WindowGroup

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (f : TotalModuli S Z → ℝ≥0∞)

def frickeGroupTest (Γ : SurfaceGroup) : ℝ≥0∞ :=
  ⨆ ρ : {ρ : TotalRepresentation S Z // totalImageState S ρ = Γ.val},
    f (Quot.mk (@TotalMarkingOrbit R n S Z) ρ.val)

theorem lt_frickeGroupTest_iff (Γ : SurfaceGroup) (a : ℝ≥0∞) :
    a < frickeGroupTest S Z f Γ ↔
      groupInFrickeScreen S Z (f ⁻¹' Ioi a) Γ := by
  rw [frickeGroupTest, lt_iSup_iff]
  constructor
  · rintro ⟨⟨ρ,hρ⟩,h⟩
    exact ⟨ρ,h,hρ⟩
  · rintro ⟨ρ,h,hρ⟩
    exact ⟨⟨ρ,hρ⟩,h⟩

theorem measurable_frickeGroupTest {m : ℕ}
    (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hf : Measurable f) : Measurable (frickeGroupTest S Z f) := by
  apply measurable_of_Ioi
  intro a
  have hSet : frickeGroupTest S Z f ⁻¹' Ioi a =
      {Γ : SurfaceGroup | groupInFrickeScreen S Z (f ⁻¹' Ioi a) Γ} :=
    Set.ext fun Γ => lt_frickeGroupTest_iff S Z f Γ a
  rw [hSet]
  exact measurableSet_groupInFrickeScreen S Z b hb _ (hf measurableSet_Ioi)

theorem frickeGroupTest_reframed (Γ : SurfaceGroup) (g : PSL2) :
    frickeGroupTest S Z f (reframedSurface Γ g) = frickeGroupTest S Z f Γ := by
  have h (a : ℝ≥0∞) :
      a < frickeGroupTest S Z f (reframedSurface Γ g) ↔ a < frickeGroupTest S Z f Γ := by
    rw [lt_frickeGroupTest_iff,lt_frickeGroupTest_iff]
    exact groupInFrickeScreen_reframed_iff S Z (f ⁻¹' Ioi a) Γ g
  apply le_antisymm <;> apply le_of_not_gt
  · intro hlt
    exact lt_irrefl _ ((h _).mp hlt)
  · intro hlt
    exact lt_irrefl _ ((h _).mpr hlt)

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

theorem frickeGroupTest_conjugate (Γ Δ : CoreGroup) (q : PSL2)
    (h : Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group) :
    frickeGroupTest S Z f Γ.val = frickeGroupTest S Z f Δ.val := by
  have hr := reframed_group_map Γ.val q⁻¹
  rw [inv_inv] at hr
  have hEq : Δ.val = reframedSurface Γ.val q⁻¹ := by
    apply Subtype.ext
    exact states_eq_of_groups_eq _ _ (h.symm.trans hr)
  rw [hEq,frickeGroupTest_reframed]

theorem frickeGroupTest_eq_of_same_group
    (ρ : TotalRepresentation S Z) (Γ : SurfaceGroup)
    (hΓ : totalImageState S ρ = Γ.val)
    (hConst : ∀ τ : TotalRepresentation S Z, totalImageState S τ = Γ.val →
      f (Quot.mk _ τ) = f (Quot.mk _ ρ)) :
    frickeGroupTest S Z f Γ = f (Quot.mk _ ρ) := by
  unfold frickeGroupTest
  exact le_antisymm (iSup_le fun τ => (hConst τ.val τ.property).le)
    (le_iSup (fun τ : {τ : TotalRepresentation S Z // totalImageState S τ = Γ.val} =>
      f (Quot.mk _ τ.val)) ⟨ρ,hΓ⟩)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
