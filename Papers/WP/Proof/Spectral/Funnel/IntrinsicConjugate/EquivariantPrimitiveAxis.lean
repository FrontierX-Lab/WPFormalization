import Papers.WP.Proof.Geometry.CoherentSL.Primitive

/-! Actual primitive axes are transported by a literal plane isometry and
its actual deck equivalence. Domain membership is preserved pointwise. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.IntrinsicConjugateProof
open WP.External.HyperbolicPacking Set
open scoped UpperHalfPlane

variable {Gamma Lambda : Subgroup DeckIsometry} {D E : Set ℍ}

lemma primitiveElement_map (e : Gamma ≃* Lambda) {a : Gamma}
    (ha : primitiveElement Gamma a) : primitiveElement Lambda (e a) := by
  intro b m hm he
  apply ha (e.symm b) m hm
  apply e.injective
  simpa only [map_pow,e.apply_symm_apply] using he

/-- No primitive-class/filling transport is a supplied premise. -/
def transportAxis (e : Gamma ≃* Lambda) (q : ℍ ≃ᵢ ℍ)
    (hAction : ∀ (a : Gamma) (z : ℍ), (e a).val (q z)=q (a.val z))
    (hDomain : ∀ z∈D, q z∈E) (a : PrimitiveAxis Gamma D) : PrimitiveAxis Lambda E where
  deck:=e a.deck
  axis:=q ∘ a.axis
  isometry:=q.isometry.comp a.isometry
  period:=a.period
  period_pos:=a.period_pos
  translates:=by intro t; exact (hAction a.deck (a.axis t)).trans (congrArg q (a.translates t))
  in_domain:=fun t => hDomain _ (a.in_domain t)
  primitive:=primitiveElement_map e a.primitive

lemma inverse_action (e : Gamma ≃* Lambda) (q : ℍ ≃ᵢ ℍ)
    (hAction : ∀ (a : Gamma) (z : ℍ), (e a).val (q z)=q (a.val z)) :
    ∀ (b : Lambda) (z : ℍ), (e.symm b).val (q.symm z)=q.symm (b.val z) := by
  intro b z
  apply q.injective
  have h:=hAction (e.symm b) (q.symm z)
  simpa only [e.apply_symm_apply,q.apply_symm_apply] using h.symm

lemma inverse_domain (q : ℍ ≃ᵢ ℍ) (hDomain : q '' D=E) : ∀ z∈E, q.symm z∈D := by
  intro z hz
  rw [←hDomain] at hz
  obtain ⟨w,hw,rfl⟩:=hz
  simpa only [q.symm_apply_apply] using hw

lemma transportAxis_deck (e : Gamma ≃* Lambda) (q : ℍ ≃ᵢ ℍ)
    (hAction : ∀ (a : Gamma) (z : ℍ), (e a).val (q z)=q (a.val z))
    (hDomain : ∀ z∈D, q z∈E) (a : PrimitiveAxis Gamma D) :
    (transportAxis e q hAction hDomain a).deck=e a.deck := rfl

end WP.V5.Spectral.IntrinsicConjugateProof
