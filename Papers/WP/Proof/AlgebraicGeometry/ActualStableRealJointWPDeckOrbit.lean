import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspUnique

/-! A marked Fricke family really does supply countable projective orbits, without any lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane
variable {d n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {X : Type}

def representative (a : PSL2) : SL₂ := (QuotientGroup.mk_surjective a).choose

theorem representative_smul (a : PSL2) (z : ℍ) :
    mobiusComplex (representative a) z = ↑(a • z) := by
  have ha : proj (representative a) = a := (QuotientGroup.mk_surjective a).choose_spec
  have he : proj (representative a) • z = representative a • z := mk_smul _ _
  rw [ha] at he
  rw [mobiusComplex, UpperHalfPlane.ofComplex_apply, he]

def deckMatrices (ρ : Model d → BorderedWP.MarkedRepresentation P L)
    (y : Model d) : Set SL₂ :=
  Set.range fun a : Deck (markedImage (ρ y)) => representative (a : PSL2)

def markedLifts (ρ : Model d → BorderedWP.MarkedRepresentation P L)
    (T : ∀ y, X → OrbitSurface (markedImage (ρ y))) (y : Model d) (s : X) : Set ℂ :=
  {z | ∃ u : ℍ, ↑u = z ∧ projection (markedImage (ρ y)) u = T y s}

theorem marked_orbit (ρ : Model d → BorderedWP.MarkedRepresentation P L)
    (T : ∀ y, X → OrbitSurface (markedImage (ρ y))) (y : Model d) :
    SingleOrbit (deckMatrices ρ) (markedLifts ρ T) y := by
  refine ⟨Set.countable_range _, ?_⟩
  rintro s _ ⟨z, rfl, hz⟩ _ ⟨w, rfl, hw⟩
  obtain ⟨a, ha⟩ := (projection_eq_iff _ w z).mp (hw.trans hz.symm)
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  rw [representative_smul]
  exact congrArg (fun u : ℍ => (u : ℂ)) ha.symm

theorem marked_lifts_nonempty (ρ : Model d → BorderedWP.MarkedRepresentation P L)
    (T : ∀ y, X → OrbitSurface (markedImage (ρ y))) (y : Model d) (s : X) :
    (markedLifts ρ T y s).Nonempty := by
  obtain ⟨u, hu⟩ := projection_surjective _ (T y s)
  exact ⟨u, u, rfl, hu⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
