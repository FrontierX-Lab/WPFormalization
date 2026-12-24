import Papers.WP.Proof.Geometry.ActualReflectionMarkedPhysicalFrontier
import Papers.WP.Proof.Geometry.ActualPrescribedPantsCore

/-! Every physical cusp and frontier class of the actual reflection pants
is one of the original three marked length labels. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Joint
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.CoreDoubleSeam
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

private theorem reflection_marks_distinct {Γ : Subgroup SL(2, ℝ)} (f : FreeGroup Bool ≃* Γ)
    (i j : Fin 3) (hne : i ≠ j) (g : Γ) :
    ¬ (f (prescribedPantsEndWords j) = g * f (prescribedPantsEndWords i) * g⁻¹ ∨
      f (prescribedPantsEndWords j) = g * (f (prescribedPantsEndWords i))⁻¹ * g⁻¹) := by
  intro h
  apply prescribedPantsEndWords_distinct_unoriented i j hne (f.symm g)
  rcases h with h | h
  · exact Or.inl (by simpa only [map_mul, map_inv, f.symm_apply_apply] using
      (congrArg f.symm h).symm)
  · exact Or.inr (by simpa only [map_mul, map_inv, f.symm_apply_apply] using
      (congrArg f.symm h).symm)

/-- The exact zero labels exhaust the actual cusps, and the exact positive
labels exhaust the actual primitive boundary classes, with the original
marked words as the representatives of both correspondences. -/
theorem effectiveReflectionDeck_physical_end_catalogue
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : FreeGroup Bool ≃* Γ) (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hTr : ∀ i, |Matrix.trace (f (prescribedPantsEndWords i)).val.val| = 2 * Real.cosh (L i / 2))
    (hPr : ∀ (i : Fin 3) (g : Γ) (m : ℕ), 2 ≤ m → g ^ m ≠ f (prescribedPantsEndWords i))
    (hEsc : ∀ (i : Fin 3) (K : Set (OrbitSurface Γ)), IsCompact K →
      ∃ z : ℍ, ∃ q : Path z (f (prescribedPantsEndWords i) • z),
        ∀ t, OrbitSurface.projection Γ (q t) ∉ K)
    (hEnds : Nat.card (ParabolicCuspClass Γ) +
      Nat.card (ConnectedComponents
        (boundary Γ (CoreCover.coreDomain (effectiveReflectionDeck Γ)))) = 3) :
    let C := CoreCover.coreDomain (effectiveReflectionDeck Γ)
    ∃ e₀ : {i : Fin 3 // L i = 0} ≃ ParabolicCuspClass Γ,
      ∃ ePos : {i : Fin 3 // 0 < L i} ≃ BoundaryPrimitiveClass Γ C,
      (∀ i, ∃ γ : primitiveParabolics Γ, γ.val = f (prescribedPantsEndWords i.val) ∧
        e₀ i = Quotient.mk (parabolicCuspSetoid Γ) γ) ∧
      (∀ i, ∃ h : 2 < |Matrix.trace (f (prescribedPantsEndWords i.val)).val.val|,
        (ePos i).val = Classes.classOf Γ (primitiveAxis Γ _ h (hPr i.val))) := by
  classical
  let G := effectiveReflectionDeck Γ
  let : DiscreteTopology G := effectiveReflectionDeck_discrete Γ
  let : IsCancelSMul G ℍ := effectiveReflectionDeck_free Γ
  let l := effectiveReflectionDeck_lift Γ
  let C := CoreCover.coreDomain G
  let Z := {i : Fin 3 // L i = 0}
  let P := {i : Fin 3 // 0 < L i}
  obtain ⟨⟨o, ho⟩, hGeo, hArea, hFrontier⟩ := effectiveReflectionDeck_core_geometry Γ f
  have hi : Invariant Γ C := WP.V5.Stage1.FGCore.core_invariant G l
  have hc : IsClosed C := CoreCover.coreDomain_closed G
  have hConv : GeodesicallyConvex C := CoreCover.coreDomain_convex G
  have hB := boundary_compact_of_projected_frontier Γ C hi hc hFrontier
  obtain ⟨_, _, _, _, hFinite, _⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hi hc hConv hGeo o ho hB hArea
  let : Finite (ParabolicCuspClass Γ) := hFinite
  let : Finite (ConnectedComponents (boundary Γ C)) :=
    finite_boundary_components_of_boundaryCompact Γ C hi hc hGeo hB
  let E := boundaryComponentsEquivPrimitive_of_boundaryCompact Γ C hi hc hGeo hB
  let : Finite (BoundaryPrimitiveClass Γ C) := Finite.of_injective E.symm E.symm.injective
  let d (i : Fin 3) : Γ := f (prescribedPantsEndWords i)
  have hNe (i : Fin 3) : d i ≠ 1 := by
    intro h
    exact prescribedPantsEndWords_ne_one i (f.injective (h.trans (map_one f).symm))
  let γ (i : Z) : primitiveParabolics Γ := ⟨d i.val, hNe i.val, by
    rw [show d i.val = f (prescribedPantsEndWords i.val) from rfl,
      hTr, i.property, zero_div, Real.cosh_zero, mul_one], hPr i.val⟩
  let c (i : Z) : ParabolicCuspClass Γ := Quotient.mk _ (γ i)
  have hcInj : Function.Injective c := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    obtain ⟨g, hg⟩ := (parabolicCuspClass_eq_iff Γ (γ i) (γ j)).mp h
    exact reflection_marks_distinct f i.val j.val hn g hg
  have hPos (i : P) : 2 < |Matrix.trace (d i.val).val.val| := by
    change 2 < |Matrix.trace (f (prescribedPantsEndWords i.val)).val.val|
    rw [hTr]
    have ht := Real.one_lt_cosh.mpr (show L i.val / 2 ≠ 0 from (half_pos i.property).ne')
    linarith
  let u (i : P) := primitiveAxis Γ (d i.val) (hPos i) (hPr i.val)
  have hDeck (i : P) : (u i).deck = deckEquiv Γ (d i.val) := rfl
  let b (i : P) : BoundaryPrimitiveClass Γ C :=
    ⟨Classes.classOf Γ (u i),
      effectiveReflectionDeck_escaping_boundary_class Γ f (d i.val) (hPos i)
        (hPr i.val) (hEsc i.val)⟩
  have hbInj : Function.Injective b := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    have hQ : Classes.classOf Γ (u i) = Classes.classOf Γ (u j) := congrArg Subtype.val h
    obtain ⟨g, hg | hg⟩ := (Classes.class_eq_iff Γ (u i) (u j)).mp hQ
    · apply reflection_marks_distinct f i.val j.val hn ((deckEquiv Γ).symm g)
      apply Or.inl
      apply (deckEquiv Γ).injective
      simpa only [hDeck, map_mul, map_inv, MulEquiv.apply_symm_apply] using hg
    · apply reflection_marks_distinct f i.val j.val hn ((deckEquiv Γ).symm g)
      apply Or.inr
      apply (deckEquiv Γ).injective
      simpa only [hDeck, map_mul, map_inv, MulEquiv.apply_symm_apply] using hg
  let F : {i : Fin 3 // ¬ L i = 0} ≃ P := Equiv.subtypeEquivRight
    (fun i => ⟨fun h => lt_of_le_of_ne (hL i) (Ne.symm h), fun h => h.ne'⟩)
  let lab : Z ⊕ P ≃ Fin 3 :=
    (Equiv.sumCongr (Equiv.refl Z) F.symm).trans (Equiv.sumCompl (fun i => L i = 0))
  have hCard : Nat.card Z + Nat.card P = 3 := by
    rw [← Nat.card_sum, Nat.card_congr lab, Nat.card_fin]
  have hCount : Nat.card (ParabolicCuspClass Γ) + Nat.card (BoundaryPrimitiveClass Γ C) = 3 := by
    rw [← Nat.card_congr E]
    exact hEnds
  have hcLe := Nat.card_le_card_of_injective c hcInj
  have hbLe := Nat.card_le_card_of_injective b hbInj
  have hcEq : Nat.card Z = Nat.card (ParabolicCuspClass Γ) := by omega
  have hbEq : Nat.card P = Nat.card (BoundaryPrimitiveClass Γ C) := by omega
  exact ⟨Equiv.ofBijective c ((Nat.bijective_iff_injective_and_card c).mpr ⟨hcInj, hcEq⟩),
    Equiv.ofBijective b ((Nat.bijective_iff_injective_and_card b).mpr ⟨hbInj, hbEq⟩),
    fun i => ⟨γ i, rfl, rfl⟩, fun i => ⟨hPos i, rfl⟩⟩

end WP.V5.Local.BorderedSource
