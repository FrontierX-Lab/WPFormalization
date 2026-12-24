import Papers.WP.Proof.Local.CoreMarking.Boundary

/-! Independently classical orientation-compatible marked-cover data. The
representation is DERIVED from the actual deck equivalence and is forced to
have exactly the prescribed actual target group. No decoder/law is a field. -/
noncomputable section
set_option autoImplicit false
set_option linter.dupNamespace false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreMarking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

/-- Pure geometric common marking data. Source and target are fixed ACTUAL
H2 quotients; the plane map is a genuine orientation-compatible homeomorphism
and intertwines the full literal deck actions. Labels retain their physical
maximal-parabolic/boundary conjugacy classes. No instance is asserted. -/
structure CoreMarking (R : CofiniteSurfaceGroup) (Gamma : SurfaceGroup) {a k : ℕ}
    (P : PeripheralSystem R.val (a+k)) (Q : PeripheralSystem Gamma a) (B : BoundarySystem Gamma k) where
  equivalence : Deck R.val ≃* Deck Gamma
  plane : ℍ ≃ₜ ℍ
  oriented : IsotopicToIdentity plane
  equivariant : ∀ (b : Deck R.val) (z : ℍ),
    plane ((b : PSL2) • z) = (equivalence b : PSL2) • plane z
  cusp_labels : ∀ i : Fin a, pslConjugateOrInverse
    (equivalence (P.generator (Fin.castAdd k i))) (Q.generator i)
  boundary_labels : ∀ i : Fin k, pslConjugateOrInverse
    (equivalence (P.generator (Fin.natAdd a i))) (B.axis i).deck

namespace CoreMarking
variable {R : CofiniteSurfaceGroup} {Gamma : SurfaceGroup} {a k : ℕ}
  {P : PeripheralSystem R.val (a+k)} {Q : PeripheralSystem Gamma a} {B : BoundarySystem Gamma k}
  (M : CoreMarking R Gamma P Q B)

def representation : FN.Representation R :=
  ⟨Gamma.val.group.subtype.comp M.equivalence.toMonoidHom⟩

@[simp] theorem representation_apply (b : Deck R.val) : M.representation.hom b = (M.equivalence b : PSL2) := rfl

lemma representation_faithful : Function.Injective M.representation.hom := by
  intro b c he
  exact M.equivalence.injective (Subtype.ext he)

/-- The actual target image is proved, not a field on a chosen raw map. -/
lemma representation_range : M.representation.hom.range = Gamma.val.group := by
  ext b
  constructor
  · rintro ⟨c,rfl⟩
    exact (M.equivalence c).property
  · intro hb
    exact ⟨M.equivalence.symm ⟨b,hb⟩,congrArg (fun c : Deck Gamma => (c : PSL2))
      (M.equivalence.apply_symm_apply ⟨b,hb⟩)⟩

lemma representation_discrete : DiscreteTopology M.representation.hom.range := by
  rw [M.representation_range]
  exact Gamma.property.1

lemma representation_torsionFree : TorsionFree M.representation.hom.range := by
  rw [M.representation_range]
  exact Gamma.property.2

lemma hasGeometricMarking : HasGeometricMarking R M.representation :=
  ⟨M.plane,M.oriented,M.equivariant⟩

end CoreMarking
end WP.V5.Local.CoreMarking
