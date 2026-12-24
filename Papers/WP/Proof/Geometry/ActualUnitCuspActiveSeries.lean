import Papers.WP.Proof.Geometry.ActualUnitCuspActiveGeometry
import Papers.WP.Proof.Geometry.ActualFirstVerticalReturn
import Papers.WP.Proof.Geometry.ActualHorizontalPeriodMass

/-! Almost every point of the actual unit cusp belongs to one active
first-return interval. The selected orbit masses add to one period. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps
open Set MeasureTheory HyperbolicCusps HyperbolicMargulis
open HyperbolicModel HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
  (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1)

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hγ : γ ∈ primitiveParabolics Γ)

include hu hγ in
theorem active_returns_cover (hf : OrbitSurface.area Γ univ ≠ ⊤) (hn : ¬IsCyclic Γ) :
    ∀ᵐ x : ℝ ∂volume, ∃ a : ActiveReturns Γ, 0 < lowerHeight a.val x := by
  filter_upwards [unitCusp_ae_firstVerticalReturn Γ hf hn γ hγ hu] with x hx
  obtain ⟨z, hz⟩ := hx
  obtain ⟨a, ha, hi⟩ := hz.1.2
  have hne := (unitCusp_shift_bound Γ γ hγ hu (a • z) a⁻¹
    (by rw [inv_smul_smul]; exact hi.ne)).2
  have hd : descends (a⁻¹ : Γ) x := by
    refine ⟨a • z, ha, ?_, ?_⟩
    · change (a⁻¹ • a • z).re = x
      rw [inv_smul_smul]
      exact hz.1.1
    · change (a⁻¹ • a • z).im < (a • z).im
      rwa [inv_smul_smul]
  have hpos := (lowerHeight_pos_iff hne (abs_diagonal_ge Γ a⁻¹) x).mpr hd
  obtain ⟨b, hb, _⟩ := unique_highest_return Γ γ hγ hu x ⟨a⁻¹, hpos⟩
  have hp := hpos.trans_le (hb a⁻¹)
  exact ⟨⟨b, x, hp, hb⟩, hp⟩

include hu hγ in
/-- Total width one, using the actual return matrices and their traces.
Each selected period is represented once, regardless of which endpoint
lies on the left of its interval. -/
theorem unitCusp_active_series (hf : OrbitSurface.area Γ univ ≠ ⊤) (hn : ¬IsCyclic Γ) :
    (∑' a : ActiveReturns Γ, if returnPole a.val ∈ Ico (0 : ℝ) 1 then
      ENNReal.ofReal (smallerMultiplier a.val / |(a.val : SL(2, ℝ)) 1 0|) else 0) = 1 := by
  classical
  let D (a : ActiveReturns Γ) := {x : ℝ | 0 < lowerHeight a.val x}
  have hm (a : ActiveReturns Γ) : MeasurableSet (D a) :=
    (isOpen_lt continuous_const (continuous_lowerHeight _ (abs_diagonal_ge Γ a.val))).measurableSet
  have hd : Pairwise fun a b => Disjoint (D a) (D b) := fun a b h =>
    activeWord_disjoint Γ γ hγ hu a.property b.property (mt Subtype.ext h)
  let e (n : ℤ) := shiftActiveReturn Γ γ n hu
  have he (n : ℤ) (a : ActiveReturns Γ) (x : ℝ) : x + n ∈ D (e n a) ↔ x ∈ D a := by
    change 0 < lowerHeight (shiftReturn Γ γ n a.val) (x + n) ↔ 0 < lowerHeight a.val x
    rw [lowerHeight_shift Γ γ hu]
  have hw (a : ActiveReturns Γ) :
      volume (D a) = ENNReal.ofReal (smallerMultiplier a.val / |(a.val : SL(2, ℝ)) 1 0|) := by
    have hc := activeWord_lower_left Γ a
    have ht := abs_diagonal_ge Γ a.val
    unfold D
    simp_rw [lowerHeight_pos_iff hc ht]
    exact volume_descends a.val hc ht
  have H := translated_interval_mass D hm hd (active_returns_cover Γ γ hu hγ hf hn)
    e he (fun a => returnPole a.val) (fun n a => returnPole_shift Γ γ hu a n)
  simpa only [hw] using H

end WP.Geometry.HyperbolicGaps
