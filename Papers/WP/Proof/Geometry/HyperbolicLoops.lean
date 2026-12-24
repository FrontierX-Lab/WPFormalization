import Papers.WP.Proof.Geometry.HyperbolicClassification
import Mathlib.Topology.Homotopy.Lifting

/-! Natural based-loop/deck correspondence for the same actual orbit surface.
No finite-area or cocompactness assumption is imposed. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups unitInterval
open Set

namespace WP.Geometry.HyperbolicModel.Loops

open OrbitSurface

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem projection_isQuotientCoveringMap : IsQuotientCoveringMap (projection Γ) Γ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The natural monodromy correspondence, with Mathlib's opposite-group
convention for concatenation explicitly retained. -/
def fundamentalGroupEquiv (z : ℍ) :
    FundamentalGroup (OrbitSurface Γ) (projection Γ z) ≃* Γᵐᵒᵖ :=
  (projection_isQuotientCoveringMap Γ).fundamentalGroupEquiv ⟨z, rfl⟩

/-- The same natural correspondence with an arbitrary lift of a fixed
surface basepoint. This lets change-of-lift conjugation keep the basepoint fixed. -/
def fiberFundamentalGroupEquiv {x : OrbitSurface Γ} (e : projection Γ ⁻¹' {x}) :
    FundamentalGroup (OrbitSurface Γ) x ≃* Γᵐᵒᵖ :=
  (projection_isQuotientCoveringMap Γ).fundamentalGroupEquiv e

/-- Replacing the lift by its actual `b`-translate conjugates the associated
deck element by `b`. This is the natural origin of deck conjugacy classes. -/
theorem deck_conjugate_of_change_lift {x : OrbitSurface Γ}
    (e : projection Γ ⁻¹' {x}) (b : Γ) (c : FundamentalGroup (OrbitSurface Γ) x) :
    (fiberFundamentalGroupEquiv Γ
      ((projection_isQuotientCoveringMap Γ).toPermFiber x b e) c).unop =
      b * (fiberFundamentalGroupEquiv Γ e c).unop * b⁻¹ := by
  let hp := projection_isQuotientCoveringMap Γ
  apply IsCancelSMul.right_cancel _ _ (b • e.val)
  calc
    (fiberFundamentalGroupEquiv Γ (hp.toPermFiber x b e) c).unop • (b • e.val) =
        (hp.isCoveringMap.monodromy c (hp.toPermFiber x b e)).val :=
      hp.unop_fundamentalGroupToMulOpposite_smul
    _ = b • (hp.isCoveringMap.monodromy c e).val :=
      congrArg Subtype.val hp.monodromy_toPermFiber
    _ = b • ((fiberFundamentalGroupEquiv Γ e c).unop • e.val) :=
      congrArg (fun z : ℍ => b • z)
        (hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := c)).symm
    _ = (b * (fiberFundamentalGroupEquiv Γ e c).unop * b⁻¹) • (b • e.val) := by
      simp only [mul_smul, inv_smul_smul]

/-- Project a genuine upstairs path from a point to its actual deck translate
to a based loop in the existing surface. -/
def projectedLoop {z : ℍ} (δ : Γ) (p : Path z (δ • z)) :
    Path (projection Γ z) (projection Γ z) :=
  (p.map (continuous_projection Γ)).cast rfl (projection_smul Γ δ z).symm

def projectedLoopClass {z : ℍ} (δ : Γ) (p : Path z (δ • z)) :
    FundamentalGroup (OrbitSurface Γ) (projection Γ z) :=
  .fromPath ⟦projectedLoop Γ δ p⟧

theorem fundamentalGroupEquiv_projectedLoop {z : ℍ} (δ : Γ) (p : Path z (δ • z)) :
    fundamentalGroupEquiv Γ z (projectedLoopClass Γ δ p) = MulOpposite.op δ := by
  let hp := projection_isQuotientCoveringMap Γ
  change hp.fundamentalGroupToMulOpposite ⟨z, rfl⟩ (projectedLoopClass Γ δ p) = _
  apply hp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  have hm := hp.isCoveringMap.monodromy_eq_of_map_eq
    (γ := (projectedLoopClass Γ δ p).toPath)
    (ex := ⟨z, rfl⟩) (ey := ⟨δ • z, projection_smul Γ δ z⟩) ⟦p⟧ (by rfl)
  exact (congrArg Subtype.val hm).symm

/-- Equality of the natural based homotopy classes is exactly equality of
the actual deck endpoints, independently of the chosen upstairs paths. -/
theorem projectedLoop_homotopic_iff {z : ℍ} (δ ε : Γ)
    (p : Path z (δ • z)) (q : Path z (ε • z)) :
    (projectedLoop Γ δ p).Homotopic (projectedLoop Γ ε q) ↔ δ = ε := by
  constructor
  · intro h
    have he : projectedLoopClass Γ δ p = projectedLoopClass Γ ε q := Quotient.sound h
    have hm := congrArg (fundamentalGroupEquiv Γ z) he
    simpa only [fundamentalGroupEquiv_projectedLoop, MulOpposite.op_inj] using hm
  · intro h
    apply Path.Homotopic.Quotient.eq.mp
    exact (fundamentalGroupEquiv Γ z).injective
      ((fundamentalGroupEquiv_projectedLoop Γ δ p).trans
        ((congrArg MulOpposite.op h).trans (fundamentalGroupEquiv_projectedLoop Γ ε q).symm))

/-- Powers of a genuine based-loop class correspond to powers of genuine
deck elements; the opposite multiplication convention causes no change for powers. -/
theorem projectedLoop_pow_root_iff {z : ℍ} (δ : Γ) (p : Path z (δ • z)) (m : ℕ) :
    (∃ c : FundamentalGroup (OrbitSurface Γ) (projection Γ z),
      c ^ m = projectedLoopClass Γ δ p) ↔ ∃ η : Γ, η ^ m = δ := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(fundamentalGroupEquiv Γ z c).unop, ?_⟩
    have hm := congrArg (fundamentalGroupEquiv Γ z) hc
    rw [map_pow, fundamentalGroupEquiv_projectedLoop] at hm
    simpa using congrArg MulOpposite.unop hm
  · rintro ⟨η, hη⟩
    refine ⟨(fundamentalGroupEquiv Γ z).symm (MulOpposite.op η), ?_⟩
    apply (fundamentalGroupEquiv Γ z).injective
    simp only [map_pow, MulEquiv.apply_symm_apply, fundamentalGroupEquiv_projectedLoop,
      ← MulOpposite.op_pow, hη]

theorem projectedLoop_primitive_iff {z : ℍ} (δ : Γ) (p : Path z (δ • z)) :
    (∀ c : FundamentalGroup (OrbitSurface Γ) (projection Γ z),
      ∀ m : ℕ, 2 ≤ m → c ^ m ≠ projectedLoopClass Γ δ p) ↔
    (∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ) := by
  constructor
  · intro h η m hm heq
    obtain ⟨c, hc⟩ := (projectedLoop_pow_root_iff Γ δ p m).mpr ⟨η, heq⟩
    exact h c m hm hc
  · intro h c m hm heq
    obtain ⟨η, hη⟩ := (projectedLoop_pow_root_iff Γ δ p m).mp ⟨c, heq⟩
    exact h η m hm hη

open Axial Axial.Classification

/-- A full actual hyperbolic-axis traversal upstairs, parametrized on the
unit interval, with endpoint the prescribed deck translate of its start. -/
def axisPath (δ : Γ) (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) :
    Path (hyperbolicAxis δ hδ 0) (δ • hyperbolicAxis δ hδ 0) where
  toFun t := hyperbolicAxis δ hδ ((t : ℝ) * translationLength δ)
  continuous_toFun := (isometry_hyperbolicAxis δ hδ).continuous.comp
    (continuous_subtype_val.mul_const _)
  source' := by simp
  target' := by
    change hyperbolicAxis δ hδ ((1 : ℝ) * translationLength δ) =
      (δ : SL(2, ℝ)) • hyperbolicAxis δ hδ 0
    simpa using (hyperbolicAxis_translates δ hδ 0).symm

/-- The natural closed curve associated with an actual hyperbolic element of
the given subgroup; this is a real path in the existing orbit surface. -/
def axisLoop (δ : Γ) (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) :
    Path (projection Γ (hyperbolicAxis δ hδ 0)) (projection Γ (hyperbolicAxis δ hδ 0)) :=
  projectedLoop Γ δ (axisPath Γ δ hδ)

theorem axisLoop_monodromy (δ : Γ) (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) :
    fundamentalGroupEquiv Γ (hyperbolicAxis δ hδ 0) (.fromPath ⟦axisLoop Γ δ hδ⟧) =
      MulOpposite.op δ := fundamentalGroupEquiv_projectedLoop Γ δ _

/-- Reversing the actual loop corresponds to the inverse deck element. -/
theorem axisLoop_reverse_monodromy (δ : Γ)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) :
    fundamentalGroupEquiv Γ (hyperbolicAxis δ hδ 0)
      (.fromPath ⟦(axisLoop Γ δ hδ).symm⟧) = MulOpposite.op δ⁻¹ := by
  change fundamentalGroupEquiv Γ (hyperbolicAxis δ hδ 0)
    ((.fromPath ⟦axisLoop Γ δ hδ⟧ : FundamentalGroup _ _)⁻¹) = _
  rw [map_inv, axisLoop_monodromy]
  rfl

/-- Every actual hyperbolic deck element determines a nontrivial natural
based homotopy class. -/
theorem axisLoop_not_nullhomotopic (δ : Γ) (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) :
    ¬ (axisLoop Γ δ hδ).Homotopic (.refl _) := by
  intro h
  have he : (.fromPath ⟦axisLoop Γ δ hδ⟧ :
      FundamentalGroup (OrbitSurface Γ) (projection Γ (hyperbolicAxis δ hδ 0))) = 1 :=
    Quotient.sound h
  have he' := congrArg (fundamentalGroupEquiv Γ (hyperbolicAxis δ hδ 0)) he
  rw [axisLoop_monodromy, map_one] at he'
  have hd : δ = 1 := MulOpposite.op_injective he'
  have hfix : (δ : SL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by simp [hd]
  exact hyperbolic_smul_ne δ hδ _ hfix

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The unit-interval parametrization traverses the actual projected axis,
with physical time scaled by the actual translation length. -/
theorem axisLoop_apply (δ : Γ) (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) (t : I) :
    axisLoop Γ δ hδ t = Axial.Quotient.axis Γ (conjugator δ hδ)
      ((t : ℝ) * translationLength δ) := rfl

/-- The full metric arc length of the natural based loop is the actual deck
translation length. The endpoints coincide, but variation records the traversal. -/
theorem eVariationOn_axisLoop (δ : Γ) (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) :
    eVariationOn (axisLoop Γ δ hδ) (univ : Set I) =
      ENNReal.ofReal (translationLength δ) := by
  let L : ℝ := translationLength δ
  have hL : 0 < L := Classification.translationLength_pos δ hδ
  let φ : I → ℝ := fun t => (t : ℝ) * L
  have hφ : MonotoneOn φ univ := fun s _ t _ hst =>
    mul_le_mul_of_nonneg_right hst hL.le
  have him : φ '' univ = Icc 0 L := by
    ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨mul_nonneg t.property.1 hL.le,
        by simpa using mul_le_mul_of_nonneg_right t.property.2 hL.le⟩
    · intro hx
      refine ⟨⟨x / L, div_nonneg hx.1 hL.le, (div_le_one hL).mpr hx.2⟩, mem_univ _, ?_⟩
      exact div_mul_cancel₀ x hL.ne'
  change eVariationOn (Axial.Quotient.axis Γ (conjugator δ hδ) ∘ φ) univ = _
  rw [eVariationOn.comp_eq_of_monotoneOn _ _ hφ, him,
    Axial.Quotient.eVariationOn_axis, sub_zero]

theorem axisLoop_length_eq_translationLength (δ : Γ)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) :
    (eVariationOn (axisLoop Γ δ hδ) (univ : Set I)).toReal = translationLength δ := by
  rw [eVariationOn_axisLoop,
    ENNReal.toReal_ofReal (Classification.translationLength_pos δ hδ).le]

theorem axisLoop_primitive_iff (δ : Γ) (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|) :
    (∀ c : FundamentalGroup (OrbitSurface Γ) (projection Γ (hyperbolicAxis δ hδ 0)),
      ∀ m : ℕ, 2 ≤ m → c ^ m ≠ .fromPath ⟦axisLoop Γ δ hδ⟧) ↔
    (∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ) :=
  projectedLoop_primitive_iff Γ δ _

end WP.Geometry.HyperbolicModel.Loops
