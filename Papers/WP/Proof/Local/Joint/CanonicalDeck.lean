import Papers.WP.Proof.Local.Representation.ConditionalMetric
import Papers.WP.Proof.External.HyperbolicSurfacePacking
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-! The PSL deck subgroup is the preimage of the source surface's actual
orientation-preserving deck isometries. It is not a freely chosen random
subgroup. No WP-family measurability or realization existence is asserted. -/

noncomputable section
set_option autoImplicit false
universe u
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
namespace WP.V5.Local.Joint
open WP.V5.Local WP.V5.Local.Representation
open WP.External.HyperbolicPacking

/-- The actual effective action, regarded as a homomorphism to isometries. -/
def pslToIsometryHom : PSL2 →* DeckIsometry where
  toFun a := IsometryEquiv.constSMul a
  map_one' := by
    apply IsometryEquiv.ext
    intro z
    exact one_smul PSL2 z
  map_mul' a b := by
    apply IsometryEquiv.ext
    intro z
    exact mul_smul a b z

@[simp] theorem pslToIsometryHom_apply (a : PSL2) (z : ℍ) :
    pslToIsometryHom a z = a • z := rfl

/-- Faithfulness here is proved from Mathlib's actual PGL action. -/
theorem pslToIsometryHom_injective : Function.Injective pslToIsometryHom := by
  intro a b hab
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  apply eq_of_smul_eq_smul (α := ℍ)
  intro z
  exact congrArg (fun f : DeckIsometry => f z) hab

/-- Fixed by the existing quotient presentation of the source surface. -/
def sourceDeck (S : QuotientSurface.{u}) : Subgroup PSL2 :=
  S.Γ.comap pslToIsometryHom

def sourceDeckHom (S : QuotientSurface.{u}) : sourceDeck S →* S.Γ where
  toFun a := ⟨pslToIsometryHom a.val, a.property⟩
  map_one' := Subtype.ext pslToIsometryHom.map_one
  map_mul' a b := Subtype.ext (pslToIsometryHom.map_mul a.val b.val)

@[simp] theorem sourceDeckHom_action (S : QuotientSurface.{u})
    (a : sourceDeck S) (z : ℍ) : (sourceDeckHom S a).val z = (a : PSL2) • z := rfl

theorem sourceDeckHom_bijective (S : QuotientSurface.{u}) :
    Function.Bijective (sourceDeckHom S) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    apply pslToIsometryHom_injective
    exact congrArg Subtype.val hab
  · intro δ
    obtain ⟨m, hm⟩ := S.orientation_preserving δ
    have heq : pslToIsometryHom (QuotientGroup.mk m : PSL2) = δ.val := by
      apply IsometryEquiv.ext
      intro z
      exact (hm z).symm
    refine ⟨⟨QuotientGroup.mk m, ?_⟩, ?_⟩
    · change pslToIsometryHom (QuotientGroup.mk m : PSL2) ∈ S.Γ
      rw [heq]
      exact δ.property
    · apply Subtype.ext
      exact heq

/-- The identification with the original deck group is an actual theorem;
there is no supplied group isomorphism field. -/
def sourceDeckEquiv (S : QuotientSurface.{u}) : sourceDeck S ≃* S.Γ :=
  MulEquiv.ofBijective (sourceDeckHom S) (sourceDeckHom_bijective S)

@[simp] theorem sourceDeckEquiv_action (S : QuotientSurface.{u})
    (a : sourceDeck S) (z : ℍ) : (sourceDeckEquiv S a).val z = (a : PSL2) • z := rfl

/-- Existing source freeness transfers to the actual effective action. -/
theorem sourceDeck_free (S : QuotientSurface.{u}) (a : sourceDeck S) (z : ℍ)
    (ha : (a : PSL2) • z = z) : a = 1 := by
  apply (sourceDeckEquiv S).injective
  simpa using S.free (sourceDeckEquiv S a) z ha

/-- Properness transfers without changing the orbit, center or radius. -/
theorem sourceDeck_proper (S : QuotientSurface.{u}) (z : ℍ) (r : ℝ) :
    {a : sourceDeck S | dist z ((a : PSL2) • z) ≤ r}.Finite := by
  have h := S.proper_orbit z r
  exact h.preimage (sourceDeckEquiv S).injective.injOn

end WP.V5.Local.Joint
