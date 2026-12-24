import Papers.WP.Proof.Local.GenuineCutModuli.Relabelling
import Papers.WP.Proof.Local.BorderedSource.CoreCoordinates

/-! Two descriptions of a literal cut component have a common change of
PSL coordinates. Its induced conjugacy preserves the intrinsic peripheral
classes specified by the original boundary deck transformations. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.BorderedSource
open scoped MatrixGroups

universe u

variable {S : QuotientSurface.{u}} {Γ₀ Γ₁ : SurfaceGroup}

private theorem coreCoordinate_sourceDeck (C : CoreCoordinateRealization S Γ₀) :
    sourceDeck S = Γ₀.val.group.map (MulAut.conj C.coordinate).toMonoidHom := by
  rw [sourceDeck, C.group_eq, Subgroup.comap_map_eq_self_of_injective pslToIsometryHom_injective]

/-- Two descriptions of the same literal component identify the same
intrinsic group by their actual coordinate change. -/
theorem coreCoordinateChange_group (C₀ : CoreCoordinateRealization S Γ₀)
    (C₁ : CoreCoordinateRealization S Γ₁) :
    Γ₀.val.group.map (MulAut.conj (C₁.coordinate⁻¹ * C₀.coordinate)).toMonoidHom = Γ₁.val.group := by
  let q := C₁.coordinate⁻¹ * C₀.coordinate
  have hMap : Γ₀.val.group.map (MulAut.conj C₀.coordinate).toMonoidHom =
      Γ₁.val.group.map (MulAut.conj C₁.coordinate).toMonoidHom :=
    (coreCoordinate_sourceDeck C₀).symm.trans (coreCoordinate_sourceDeck C₁)
  ext b
  change b ∈ Γ₀.val.group.map (MulAut.conj q).toMonoidHom ↔ b ∈ Γ₁.val.group
  constructor
  · rintro ⟨a, ha, rfl⟩
    change q * a * q⁻¹ ∈ Γ₁.val.group
    have ha' : C₀.coordinate * a * C₀.coordinate⁻¹ ∈
        Γ₁.val.group.map (MulAut.conj C₁.coordinate).toMonoidHom :=
      hMap ▸ Subgroup.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨x, hx, he⟩ := ha'
    change C₁.coordinate * x * C₁.coordinate⁻¹ = C₀.coordinate * a * C₀.coordinate⁻¹ at he
    have h : q * a * q⁻¹ = x := calc
      _ = C₁.coordinate⁻¹ * (C₀.coordinate * a * C₀.coordinate⁻¹) * C₁.coordinate := by
        dsimp [q]
        group
      _ = _ := by rw [← he]; group
    exact h.symm ▸ hx
  · intro hb
    have hb' : C₁.coordinate * b * C₁.coordinate⁻¹ ∈
        Γ₀.val.group.map (MulAut.conj C₀.coordinate).toMonoidHom :=
      hMap.symm ▸ Subgroup.mem_map.mpr ⟨b, hb, rfl⟩
    obtain ⟨a, ha, he⟩ := hb'
    refine Subgroup.mem_map.mpr ⟨a, ha, ?_⟩
    change C₀.coordinate * a * C₀.coordinate⁻¹ = C₁.coordinate * b * C₁.coordinate⁻¹ at he
    change q * a * q⁻¹ = b
    calc
      _ = C₁.coordinate⁻¹ * (C₀.coordinate * a * C₀.coordinate⁻¹) * C₁.coordinate := by
        dsimp [q]
        group
      _ = _ := by rw [he]; group

private theorem sameBoundary_actualPSL {b : DeckIsometry} {p : PSL2}
    (h : SameBoundaryDeckClass S b p) :
    ∃ d : sourceDeck S, b = pslToIsometryHom ((d : PSL2) * p * (d : PSL2)⁻¹) ∨
      b = pslToIsometryHom ((d : PSL2) * p⁻¹ * (d : PSL2)⁻¹) := by
  obtain ⟨d, hd⟩ := h
  let a := (sourceDeckEquiv S).symm d
  have heq : pslToIsometryHom (a : PSL2) = (d : DeckIsometry) :=
    congrArg Subtype.val ((sourceDeckEquiv S).apply_symm_apply d)
  exact ⟨a, by simpa only [map_mul, map_inv, heq] using hd⟩

/-- If both represented boundary words give the same original boundary
transformation, the coordinate change preserves its class inside the
actual target group, even when the two choices reverse orientation. -/
theorem coreCoordinateChange_peripheral (C₀ : CoreCoordinateRealization S Γ₀)
    (C₁ : CoreCoordinateRealization S Γ₁) (b : DeckIsometry) (p₀ p₁ : PSL2)
    (h₀ : SameBoundaryDeckClass S b (C₀.coordinate * p₀ * C₀.coordinate⁻¹))
    (h₁ : SameBoundaryDeckClass S b (C₁.coordinate * p₁ * C₁.coordinate⁻¹)) :
    let q := C₁.coordinate⁻¹ * C₀.coordinate
    WP.V5.DecoratedCutCandidate.PeripheralDeckConjugate Γ₁ (q * p₀ * q⁻¹) p₁ := by
  let q := C₁.coordinate⁻¹ * C₀.coordinate
  let s₀ := C₀.coordinate * p₀ * C₀.coordinate⁻¹
  let s₁ := C₁.coordinate * p₁ * C₁.coordinate⁻¹
  obtain ⟨a₀, ha₀⟩ := sameBoundary_actualPSL h₀
  obtain ⟨a₁, ha₁⟩ := sameBoundary_actualPSL h₁
  let v := a₀⁻¹ * a₁
  have hs : s₀ = (v : PSL2) * s₁ * (v : PSL2)⁻¹ ∨
      s₀ = (v : PSL2) * s₁⁻¹ * (v : PSL2)⁻¹ := by
    rcases ha₀ with h0 | h0 <;> rcases ha₁ with h1 | h1
    · have h := pslToIsometryHom_injective (h0.symm.trans h1)
      left
      calc
        s₀ = (a₀ : PSL2)⁻¹ * ((a₀ : PSL2) * s₀ * (a₀ : PSL2)⁻¹) * (a₀ : PSL2) := by group
        _ = _ := by rw [h]; simp only [v, s₁, Subgroup.coe_mul, Subgroup.coe_inv]; group
    · have h := pslToIsometryHom_injective (h0.symm.trans h1)
      right
      calc
        s₀ = (a₀ : PSL2)⁻¹ * ((a₀ : PSL2) * s₀ * (a₀ : PSL2)⁻¹) * (a₀ : PSL2) := by group
        _ = _ := by rw [h]; simp only [v, s₁, Subgroup.coe_mul, Subgroup.coe_inv]; group
    · have h := pslToIsometryHom_injective (h0.symm.trans h1)
      right
      calc
        s₀ = ((a₀ : PSL2)⁻¹ * ((a₀ : PSL2) * s₀⁻¹ * (a₀ : PSL2)⁻¹) * (a₀ : PSL2))⁻¹ := by group
        _ = _ := by rw [h]; simp only [v, s₁, Subgroup.coe_mul, Subgroup.coe_inv]; group
    · have h := pslToIsometryHom_injective (h0.symm.trans h1)
      left
      calc
        s₀ = ((a₀ : PSL2)⁻¹ * ((a₀ : PSL2) * s₀⁻¹ * (a₀ : PSL2)⁻¹) * (a₀ : PSL2))⁻¹ := by group
        _ = _ := by rw [h]; simp only [v, s₁, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hv : (v : PSL2) ∈ Γ₁.val.group.map (MulAut.conj C₁.coordinate).toMonoidHom :=
    (coreCoordinate_sourceDeck C₁) ▸ v.property
  obtain ⟨d, hd, hD⟩ := hv
  change C₁.coordinate * d * C₁.coordinate⁻¹ = (v : PSL2) at hD
  change WP.V5.DecoratedCutCandidate.PeripheralDeckConjugate Γ₁ (q * p₀ * q⁻¹) p₁
  refine ⟨⟨d, hd⟩, ?_⟩
  change q * p₀ * q⁻¹ = d * p₁ * d⁻¹ ∨ q * p₀ * q⁻¹ = d * p₁⁻¹ * d⁻¹
  rcases hs with h | h
  · left
    calc
      _ = C₁.coordinate⁻¹ * s₀ * C₁.coordinate := by dsimp [q, s₀]; group
      _ = _ := by rw [h, ← hD]; dsimp [s₁]; group
  · right
    calc
      _ = C₁.coordinate⁻¹ * s₀ * C₁.coordinate := by dsimp [q, s₀]; group
      _ = _ := by rw [h, ← hD]; dsimp [s₁]; group

end WP.V5.GenuineChildCut
