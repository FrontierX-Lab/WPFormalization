import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility

/-! Two coherent lifts of one effective deck group give the same actual
parabolic cusp catalogue for a common upstairs chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Local WP.V5.Stage1.CoherentLift
open WP.V5.Spectral.ActualCuspCountProof

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l₁ l₂ : SL2Lift Γ)
local instance coherentChamberDiscreteLeft : DiscreteTopology l₁.group := lift_discrete Γ l₁
local instance coherentChamberFreeLeft : IsCancelSMul l₁.group ℍ := lift_free Γ l₁
local instance coherentChamberDiscreteRight : DiscreteTopology l₂.group := lift_discrete Γ l₂
local instance coherentChamberFreeRight : IsCancelSMul l₂.group ℍ := lift_free Γ l₂

private abbrev coherentDeckEquiv := l₁.equivalence.trans l₂.equivalence.symm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem coherent_deck_same_projective (a : l₁.group) :
    (QuotientGroup.mk ((coherentDeckEquiv Γ l₁ l₂ a) : SL(2, ℝ)) : PSL2) =
      QuotientGroup.mk (a : SL(2, ℝ)) := by
  rw [l₂.projects, l₁.projects]
  exact congrArg Subtype.val (l₂.equivalence.apply_symm_apply (l₁.equivalence a))

private theorem mem_pieceGroup_iff_stabilizes
    (Δ : Subgroup SL(2, ℝ)) (F : Finset (Classes.Primitive Δ)) (z : ℍ) (a : Δ) :
    (a : SL(2, ℝ)) ∈ pieceGroup Δ F z ↔ a ∈ pieceStabilizer Δ F z := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := Subgroup.mem_map.mp h
    have ha : q = a := Subtype.ext he
    exact ha ▸ hq
  · intro h
    exact Subgroup.mem_map.mpr ⟨a, h, rfl⟩

/-- The literal stabilizer groups of the same upstairs chamber are
identified by the effective-action change of lift. -/
def coherentChamberGroupEquiv
    (F₁ : Finset (Classes.Primitive l₁.group)) (F₂ : Finset (Classes.Primitive l₂.group))
    (z : ℍ) (h : cutComponent l₁.group F₁ z = cutComponent l₂.group F₂ z) :
    pieceGroup l₁.group F₁ z ≃* pieceGroup l₂.group F₂ z := by
  let e := coherentDeckEquiv Γ l₁ l₂
  let i₁ := Subgroup.inclusion (pieceGroup_le l₁.group F₁ z)
  let i₂ := Subgroup.inclusion (pieceGroup_le l₂.group F₂ z)
  have hStab (a : l₁.group) :
      (a : SL(2, ℝ)) ∈ pieceGroup l₁.group F₁ z ↔
        (e a : SL(2, ℝ)) ∈ pieceGroup l₂.group F₂ z := by
    rw [mem_pieceGroup_iff_stabilizes, mem_pieceGroup_iff_stabilizes]
    have hAct : (fun x : ℍ => a • x) = fun x => e a • x := by
      funext x
      change ((a : SL(2, ℝ)) • x) = ((e a : SL(2, ℝ)) • x)
      exact congrArg (fun g : PSL2 => g • x) (coherent_deck_same_projective Γ l₁ l₂ a).symm
    change (fun x : ℍ => a • x) '' cutComponent l₁.group F₁ z = cutComponent l₁.group F₁ z ↔
      (fun x : ℍ => e a • x) '' cutComponent l₂.group F₂ z = cutComponent l₂.group F₂ z
    rw [hAct, h]
  let f (a : pieceGroup l₁.group F₁ z) : pieceGroup l₂.group F₂ z :=
    ⟨(e (i₁ a)).val, (hStab (i₁ a)).mp a.property⟩
  let g (b : pieceGroup l₂.group F₂ z) : pieceGroup l₁.group F₁ z :=
    ⟨(e.symm (i₂ b)).val, (hStab (e.symm (i₂ b))).mpr
      (by rw [e.apply_symm_apply]; exact b.property)⟩
  exact
    { toFun := f
      invFun := g
      left_inv := fun a => Subtype.ext (congrArg (fun x : l₁.group => x.val) (e.symm_apply_apply (i₁ a)))
      right_inv := fun b => Subtype.ext (congrArg (fun x : l₂.group => x.val) (e.apply_symm_apply (i₂ b)))
      map_mul' := fun a b => Subtype.ext (congrArg (fun x : l₂.group => x.val) (map_mul e (i₁ a) (i₁ b))) }

/-- Primitive parabolic classes and their counts are independent of the
choice of coherent lift of the same marked upstairs chamber. -/
def coherentChamberCuspEquiv
    (F₁ : Finset (Classes.Primitive l₁.group)) (F₂ : Finset (Classes.Primitive l₂.group))
    (z : ℍ) (h : cutComponent l₁.group F₁ z = cutComponent l₂.group F₂ z) :
    ParabolicCuspClass (pieceGroup l₁.group F₁ z) ≃ ParabolicCuspClass (pieceGroup l₂.group F₂ z) := by
  let e := coherentChamberGroupEquiv Γ l₁ l₂ F₁ F₂ z h
  apply parabolicCuspEquivOfAbsTrace e
  intro a
  let a₁ : l₁.group := Subgroup.inclusion (pieceGroup_le l₁.group F₁ z) a
  have hProj : (QuotientGroup.mk (e a : SL(2, ℝ)) : PSL2) = QuotientGroup.mk (a : SL(2, ℝ)) :=
    coherent_deck_same_projective Γ l₁ l₂ a₁
  rcases sl_mk_eq_sign _ _ hProj with he | he
  · exact congrArg (fun b : SL(2, ℝ) => |Matrix.trace b.val|) he
  · rw [he]
    change |Matrix.trace (-(a : SL(2, ℝ)).val)| = _
    rw [Matrix.trace_neg, abs_neg]

end WP.V5.Stage1.DenseCuspZero
