import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPSL
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationTurn
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy
import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.CanonicalCrosscap
import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.PlanarMobiusExclusion

/-! The glide reflection of a Möbius strip is incompatible with a complex atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups ComplexConjugate unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.CircleLift Surface.Sphere.Monodromy

def glide : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.addRight 1)

theorem glide_fixed_free (z : ℂ) : glide z ≠ z := by
  intro he
  have h : (conj z + 1).re = z.re := congrArg Complex.re he
  simp at h

theorem glide_obstruction {N : Type} [TopologicalSpace N] (E : ℂ ≃ₜ N)
    (H : I → N ≃ₜ N) (hc : Continuous (fun p : I × N => H p.1 p.2))
    (h₀ : ∀ z, H 0 (E z) = E z) (h₁ : ∀ z, H 1 (E z) = E (glide z)) : False := by
  let F (p : I × Circle) :=
    E.symm (H p.1 (E p.2)) - E.symm (H p.1 (E 0))
  have hf : Continuous F :=
    (E.symm.continuous.comp (hc.comp (continuous_fst.prodMk
      (E.continuous.comp (continuous_subtype_val.comp continuous_snd))))).sub
      (E.symm.continuous.comp (hc.comp (continuous_fst.prodMk continuous_const)))
  have hn (p : I × Circle) : F p ≠ 0 :=
    sub_ne_zero.mpr fun h => p.2.coe_ne_zero (E.injective
      ((H p.1).injective (E.symm.injective h)))
  have he : (1 : ℤ) = -1 := by
    refine turn_id.symm.trans (Eq.trans ?_ turn_conj)
    apply turn_homotopy F hf hn
    · intro z
      simp [F, h₀]
    intro z
    simp only [F, h₁, E.symm_apply_apply]
    change conj (z : ℂ) + 1 - (conj (0 : ℂ) + 1) = _
    simp
  norm_num at he

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N] {p : ℂ → M}

theorem Coordinate.symmetry {E : ℂ ≃ₜ N} (h : Coordinate p E)
    (g : ℂ ≃ₜ ℂ) (hg : ∀ z, p (g z) = p z) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (E.symm.trans (g.trans E)) := by
  intro z
  have he : p ∘ (g ∘ E.symm) = p ∘ E.symm := funext (fun w => hg _)
  exact h.2 (g ∘ E.symm) z (g.continuous.comp E.symm.continuous).continuousAt
    (by rw [he]; exact h.1 _)

/-- Uniformizing the pulled-back atlas turns a deck map into a holomorphic automorphism.
Such maps cannot realize a glide reflection. -/
theorem no_glide [IsManifold 𝓘(ℂ) ∞ M] (hp : IsLocalHomeomorph p)
    (hg : ∀ z, p (glide z) = p z) : False := by
  have hi (z) : p (glide.symm z) = p z :=
    (hg _).symm.trans (congrArg p (glide.apply_symm_apply z))
  rcases uniformize hp with ⟨E, hE⟩ | ⟨E, hE⟩
  · let F := E.symm.trans (glide.trans E)
    have ha (z) : F (E z) = E (glide z) := congrArg (E ∘ glide) (E.symm_apply_apply z)
    have hf (w) : F w ≠ w := by
      obtain ⟨z, rfl⟩ := E.surjective w
      rw [ha]
      exact E.injective.ne (glide_fixed_free z)
    have he := translation F ((hE.symmetry glide hg).contDiff.differentiable (by simp))
      ((hE.symmetry glide.symm hi).contDiff.differentiable (by simp)) hf
    refine glide_obstruction E (fun t => Homeomorph.addRight ((t : ℝ) • F 0)) ?_ ?_ ?_
    · exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul
        continuous_const)
    · intro z
      change E z + ((0 : I) : ℝ) • F 0 = E z
      simp
    intro z
    change E z + ((1 : I) : ℝ) • F 0 = _
    simpa using (he (E z)).symm.trans (ha z)
  let F := E.symm.trans (glide.trans E)
  obtain ⟨A, hA⟩ := Disc.half_plane_rigidity F
    (fun z => removable_at z F F.continuous.continuousAt
      (Eventually.of_forall (hE.symmetry glide hg)))
    (fun z => removable_at z F.symm F.symm.continuous.continuousAt
      (Eventually.of_forall (hE.symmetry glide.symm hi)))
  obtain ⟨H, h₀, h₁, hc, _⟩ := psl_smul_isotopicToIdentity (QuotientGroup.mk A)
  refine glide_obstruction E H hc (fun z => congrArg (fun f : ℍ ≃ₜ ℍ => f (E z)) h₀) ?_
  intro z
  rw [show H 1 = _ from h₁]
  exact (hA (E z)).symm.trans (congrArg (E ∘ glide) (E.symm_apply_apply z))

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
