import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphFrames
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspSlots
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledParabolicGeneration

/-! The prescribed zero slots carry the original inherited cusp labels
and their literal marked PSL generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_conjugate_iff)
open GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {peripheral : ∀ c, FN.PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (peripheral c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ}

def prescribedReferenceCuspDeck
    (ρ : ∀ c, BorderedWP.MarkedRepresentation (peripheral c) (D.boundaryLengths x.val c))
    (j : Fin n) : PSL2 :=
  (ρ (D.cuspVertex j)).val.hom
    ((peripheral (D.cuspVertex j)).generator (prescribedCuspSlot D j))

namespace ReferencePantsGraphFrames

variable (F : ReferencePantsGraphFrames D x peripheral ρ τ) (q : Fin D.components → PSL2)

def placedCuspDeck (q : Fin D.components → PSL2) (j : Fin n) : PSL2 :=
  q (D.cuspVertex j) * prescribedReferenceCuspDeck ρ j * (q (D.cuspVertex j))⁻¹

theorem placedCuspDeck_mem (j : Fin n) :
    placedCuspDeck (ρ := ρ) q j ∈ (F.nativeAlgebra q).group (D.cuspVertex j) :=
  ⟨_,⟨_,rfl⟩,rfl⟩

theorem placedCuspDeck_isParabolic (q : Fin D.components → PSL2) (j : Fin n) :
    IsParabolicPSL (placedCuspDeck (ρ := ρ) q j) := by
  let c := D.cuspVertex j
  let i := prescribedCuspSlot D j
  let g := (peripheral c).generator i
  apply (isParabolicPSL_conjugate_iff (q c) _).mpr
  exact ((ρ c).property.cusps g).mpr
    ⟨i,1,1,prescribedCuspSlot_length D x j,one_ne_zero,by simp [g]⟩

end ReferencePantsGraphFrames
end WP.V5.Stage1.DisjointCarriers
