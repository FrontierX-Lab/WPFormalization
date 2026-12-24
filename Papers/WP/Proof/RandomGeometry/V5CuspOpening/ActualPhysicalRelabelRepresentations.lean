import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling
import Papers.WP.Proof.Local.WeilPetersson.MarkedRepresentations

/-! A relabelled original holonomy representation identifies the actual
marked cusp in the two physical quotient groups. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.BoundaryRelabelProposal

/-- A genuine reference relabeling transports each selected cusp on the
same two actual quotients. The frame for the selected cusp may incorporate
a change of lift by an actual deck transformation. -/
theorem actual_source_peripheral_relabel_of_precomposition
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    {σ : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P σ)
    (ρ τ : MarkedRepresentation P)
    (hτ : ∀ a, τ.val.hom a = ρ.val.hom (r.deck a))
    {Γ Δ : SurfaceGroup} (QΓ : PeripheralSystem Γ n) (QΔ : PeripheralSystem Δ n)
    (hΓ : IsSameLabelledSource P ρ Γ QΓ) (hΔ : IsSameLabelledSource P τ Δ QΔ)
    (i : Fin n) :
    ∃ a : PSL2, (Deck Γ).map (MulAut.conj a).toMonoidHom = Deck Δ ∧
      (a * (QΓ.generator (σ i) : PSL2) * a⁻¹ = (QΔ.generator i : PSL2) ∨
       a * (QΓ.generator (σ i) : PSL2) * a⁻¹ = (QΔ.generator i : PSL2)⁻¹) := by
  obtain ⟨g, hg, hgenΓ⟩ := hΓ
  obtain ⟨h, hh, hgenΔ⟩ := hΔ
  obtain ⟨u, hu⟩ := hgenΓ (σ i)
  obtain ⟨v, hv⟩ := hgenΔ i
  obtain ⟨b, hb⟩ := r.peripheral i
  let E := ρ.val.hom.range
  have hRange : τ.val.hom.range = E := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨r.deck z, (hτ z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨r.deck.symm z, by rw [hτ, r.deck.apply_symm_apply]⟩
  let t := ρ.val.hom (r.deck v * b * u⁻¹)
  have ht : t ∈ E := ⟨_, rfl⟩
  let a := h⁻¹ * t * g
  have hTransport (x : PSL2) :
      h * (a * x * a⁻¹) * h⁻¹ = t * (g * x * g⁻¹) * t⁻¹ := by
    dsimp [a]
    group
  have hMem (x : PSL2) : a * x * a⁻¹ ∈ Deck Δ ↔ x ∈ Deck Γ := by
    rw [hh, hRange, hTransport, hg]
    constructor
    · intro hx
      have H := E.mul_mem (E.mul_mem (E.inv_mem ht) hx) ht
      convert H using 1
      group
    · intro hx
      exact E.mul_mem (E.mul_mem ht hx) (E.inv_mem ht)
  refine ⟨a, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hMem y).mpr hy
    · intro hx
      let y := a⁻¹ * x * a
      have hy : a * y * a⁻¹ = x := by dsimp [y]; group
      exact ⟨y, (hMem y).mp (hy.symm ▸ hx), hy⟩
  · have hValue : a * (QΓ.generator (σ i) : PSL2) * a⁻¹ =
        h⁻¹ * (ρ.val.hom (r.deck v) *
          (ρ.val.hom b * ρ.val.hom (P.generator (σ i)) * (ρ.val.hom b)⁻¹) *
          (ρ.val.hom (r.deck v))⁻¹) * h := by
      rw [hu]
      dsimp [a, t]
      simp only [map_mul, map_inv]
      group
    rcases hb with hb | hb
    · left
      rw [hv, hτ, hτ, hb]
      simpa only [map_mul, map_inv] using hValue
    · right
      rw [hv, hτ, hτ, hb, hValue]
      simp only [map_mul, map_inv]
      group

end WP.V5.CuspOpening
