import Papers.WP.Proof.Local.BorderedSource.ReferenceCutCover

/-! The fibre of the original reference cut does not distinguish two
label-preserving changes marking the very same unoriented native primitive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN (PeripheralSystem)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} {M : WPSource.GeometricMarkingGroup P}

/-- In a fixed physical gauge, changes taking the reference curve to the
same primitive differ by its actual unoriented stabilizer. The same
representative on the reference-cut cover therefore serves both changes. -/
theorem referenceCutPoint_eq_of_same_marked_curve
    (ρ σ τ : BorderedWP.MarkedRepresentation P L) (b : Deck R.val)
    (a c : M.geometricAut)
    (hσ : ∀ w : Deck R.val, σ.val.hom w = ρ.val.hom (a.val w))
    (hτ : ∀ w : Deck R.val, τ.val.hom w = ρ.val.hom (c.val w))
    (hCurve : pslConjugateOrInverse (a.val b) (c.val b)) :
    referenceCutPoint b σ = referenceCutPoint b τ := by
  let d : M.geometricAut := a⁻¹ * c
  have hd (x : Deck R.val) : d.val x = a.val.symm (c.val x) := rfl
  have hFix : pslConjugateOrInverse b (d.val b) := by
    obtain ⟨q,hq | hq⟩ := hCurve
    · exact ⟨a.val.symm q,Or.inl (by
        simpa only [hd,map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg a.val.symm hq)⟩
    · exact ⟨a.val.symm q,Or.inr (by
        simpa only [hd,map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg a.val.symm hq)⟩
  apply Quot.sound
  refine ⟨d.val,(M.geometric_mem d.val).mp d.property,hFix,1,fun x => ?_⟩
  rw [hτ,hσ,hd,MulEquiv.apply_symm_apply,inv_one,one_mul,mul_one]

end WP.V5.Local.BorderedSource
