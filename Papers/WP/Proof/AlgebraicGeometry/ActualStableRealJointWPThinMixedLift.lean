import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinHandoff

/-! The mixed holonomy lift retains the actual zero-labelled primitive parabolics. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace WP.Geometry.HyperbolicGaps.Normal.BasedPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP Physical.Holonomy.Goldman.Periods.Filling
open ShortExit

namespace Mixed

variable {n : ℕ} {R : CofiniteSurfaceGroup} {Q : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation Q L)

local notation "Λ" => BorderedWP.markedImage ρ
local notation "Δ" => linearGroup Λ
local notation "C" => classicalLift (Deck Λ) (And.right (Subtype.property Λ))
local notation "SL₂" => SL(2, ℝ)

def deckEquiv : Deck R.val ≃* Deck Λ :=
  MulEquiv.ofBijective ρ.val.hom.rangeRestrict
    ⟨fun _ _ h => ρ.property.faithful (congrArg Subtype.val h),
      ρ.val.hom.rangeRestrict_surjective⟩

def lift : Deck R.val ≃* Δ := (deckEquiv ρ).trans (C).equivalence.symm

theorem lift_eval (a : Deck R.val) :
    ((C).equivalence (lift ρ a) : PSL2) = ρ.val.hom a :=
  congrArg (fun b : Deck Λ => (b : PSL2))
    ((C).equivalence.apply_symm_apply (deckEquiv ρ a))

theorem lift_smul (a : Deck R.val) (x : ℍ) :
    (lift ρ a : SL₂) • x = ρ.val.hom a • x := by
  rw [← lift_action _ (C) (lift ρ a) x,lift_eval]

theorem peripheral (i : Fin n) (hi : L i = 0) :
    lift ρ (Q.generator i) ∈ primitiveParabolics Δ := by
  have h : IsParabolicPSL ((C).equivalence (lift ρ (Q.generator i)) : PSL2) := by
    rw [lift_eval]
    exact (ρ.property.cusps _).mpr ⟨i,1,1,hi,one_ne_zero,by simp⟩
  obtain ⟨ha,hb⟩ := (Developing.parabolic_lift_iff Λ (C) _).mp h
  refine ⟨ha,hb,?_⟩
  intro b k hk he
  obtain ⟨c,rfl⟩ := (lift ρ).surjective b
  rw [← map_pow] at he
  exact (Q.primitive i).2 c k hk ((lift ρ).injective he)

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
