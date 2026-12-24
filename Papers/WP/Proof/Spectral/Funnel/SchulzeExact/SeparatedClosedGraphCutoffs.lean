import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CutoffResolventIdentities

/-! The separated original cutoff commutators use their actual
differential support on each closed operator domain. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- In a separated nested cutoff comparison, the exterior relative
inverse is exactly the product of the two original graph commutators
and the original interior inverse. The support condition acts on the
graph commutator directly. -/
theorem separated_relative_resolvent_from_closed_graph_cutoffs
    (A : H →ₗ.[ℂ] H) (B : E →ₗ.[ℂ] E) (β : ℂ)
    (R : H →L[ℂ] H) (S χ : E →L[ℂ] E) (T : H →L[ℂ] E) (U : E →L[ℂ] H)
    (D : A.domain →ₗ[ℂ] E) (C : B.domain →ₗ[ℂ] H)
    (hRightR : ∀ f : H, ∃ h : R f ∈ A.domain, A ⟨R f,h⟩ - β • R f = f)
    (hLeftR : ∀ u : A.domain, R (A u - β • (u : H)) = (u : H))
    (hRightS : ∀ f : E, ∃ h : S f ∈ B.domain, B ⟨S f,h⟩ - β • S f = f)
    (hLeftS : ∀ v : B.domain, S (B v - β • (v : E)) = (v : E))
    (hT : ∀ u : A.domain, T (u : H) ∈ B.domain)
    (hU : ∀ v : B.domain, U (v : E) ∈ A.domain)
    (hTD : ∀ u : A.domain, B ⟨T (u : H),hT u⟩ - T (A u) = D u)
    (hUC : ∀ v : B.domain, A ⟨U (v : E),hU v⟩ - U (B v) = C v)
    (hOff : ∀ v : B.domain, D ⟨U (v : E),hU v⟩ = 0)
    (hGlue : ∀ x : E, T (U (χ x)) = χ x) (x : E) :
    let v : B.domain := ⟨S (χ x),(hRightS (χ x)).choose⟩
    let w : A.domain := ⟨R (C v),(hRightR (C v)).choose⟩
    χ (T (R (U (χ x)))) - χ (S (χ x)) = -(χ (S (D w))) := by
  dsimp only
  let v : B.domain := ⟨S (χ x),(hRightS (χ x)).choose⟩
  let w : A.domain := ⟨R (C v),(hRightR (C v)).choose⟩
  let u : A.domain := ⟨R (U (χ x)),(hRightR (U (χ x))).choose⟩
  let b : A.domain := ⟨U (v : E),hU v⟩
  have hFwd : T (R (U (χ x))) - S (T (U (χ x))) = S (D u) :=
    cutoff_resolvent_commutator A B β R S T D hT hTD hRightR hLeftS (U (χ x))
  have hBwd : U (S (χ x)) - R (U (χ x)) = R (C v) :=
    cutoff_resolvent_commutator B A β S R U C hU hUC hRightS hLeftR (χ x)
  have hu : u = b - w := by
    apply Subtype.ext
    change R (U (χ x)) = U (S (χ x)) - R (C v)
    rw [← hBwd]
    abel
  have hD : D u = -(D w) := by rw [hu,map_sub,hOff v,zero_sub]
  rw [hGlue x,hD,map_neg] at hFwd
  change χ (T (R (U (χ x)))) - χ (S (χ x)) = -(χ (S (D w)))
  rw [← map_sub,hFwd,map_neg]

end WP.V5.Spectral.SchulzeExact
