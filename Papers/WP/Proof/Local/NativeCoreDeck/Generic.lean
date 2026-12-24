import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveAxis

/-! The exact actual PSL deck group of a native SL quotient source.
This is algebraic and does NOT require the source domain to be all H². -/
noncomputable section
set_option autoImplicit false
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeCoreDeck
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

lemma lifted_deck_isometry (Gamma : Subgroup PSL2) (l : SL2Lift Gamma) (a : l.group) :
    pslToIsometryHom (l.equivalence a)=deckAction l.group a := by
  apply IsometryEquiv.ext
  intro z
  exact lift_action Gamma l a z

/-- The source's LITERAL deck-isometry group fixes its exact effective PSL
subgroup. No metric-only map is promoted to an oriented PSL identification,
and neither coarea nor peripheral trace signs occur in the statement. -/
theorem sourceDeck_eq_of_lift (S : QuotientSurface.{u}) (Gamma : Subgroup PSL2)
    (l : SL2Lift Gamma) (hGroup : S.Γ=DeckGroup l.group) : sourceDeck S=Gamma := by
  ext g
  change pslToIsometryHom g ∈ S.Γ ↔ g ∈ Gamma
  rw [hGroup]
  constructor
  · intro hg
    obtain ⟨a,ha⟩ := hg
    have he : (l.equivalence a : PSL2)=g :=
      pslToIsometryHom_injective ((lifted_deck_isometry Gamma l a).trans ha)
    exact he ▸ (l.equivalence a).property
  · intro hg
    let a := l.equivalence.symm ⟨g,hg⟩
    refine ⟨a,?_⟩
    rw [←lifted_deck_isometry Gamma l a]
    change pslToIsometryHom (l.equivalence (l.equivalence.symm ⟨g,hg⟩))=pslToIsometryHom g
    rw [l.equivalence.apply_symm_apply]

end WP.V5.Local.NativeCoreDeck
