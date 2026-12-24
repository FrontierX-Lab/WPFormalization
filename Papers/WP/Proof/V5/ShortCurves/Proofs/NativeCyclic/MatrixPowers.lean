import Papers.WP.Proof.Local.Joint.CanonicalDeck
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarExcursions.DeckTrace

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeCyclic
open WP.External.HyperbolicPacking WP.V5.Local.Joint

/-- Integer powers of one chosen pointwise SL representative act exactly as
the original source deck powers, without a global coherent SL lift. -/
lemma matrix_zpow_representation (S : QuotientSurface.{u}) (δ : S.Γ)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z) (n : ℤ) (z : ℍ) :
    (M^n) • z = (δ^n).val z := by
  let φ : SL(2, ℝ) →* DeckIsometry :=
    pslToIsometryHom.comp (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have hφ (A : SL(2, ℝ)) (q : ℍ) : φ A q = A • q := rfl
  have he : φ M = δ.val := by
    apply IsometryEquiv.ext
    intro q
    exact (hM q).symm
  have hp : φ (M^n) = (δ.val)^n := by rw [map_zpow,he]
  have hpoint := congrArg (fun f : DeckIsometry => f z) hp
  simpa only [hφ,Subgroup.coe_zpow] using hpoint

end WP.V5.Stage1.NativeCyclic
