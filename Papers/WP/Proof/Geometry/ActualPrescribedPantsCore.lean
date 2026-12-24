import Papers.WP.Proof.Geometry.ActualPantsReflectionTailSeparation
import Papers.WP.Proof.Geometry.ActualReflectionCoreThreeEnded
import Papers.WP.Proof.Geometry.ActualPrescribedPantsEscapingCircuits
import Papers.WP.Proof.Geometry.PrescribedPantsPrimitiveWords

/-! The rank-two marked reflection realization has an actual genus-zero
convex core for every prescribed boundary length triple. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Matrix Topology
open Set

namespace WP.V5.Local.BorderedSource

open WP.V5.Local
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCusps

/-- All prescribed length triples with one specified positive member are
realized by a discrete, marked actual deck with a genuine genus-zero core.
The three labelled words retain their exact traces and positive periods. -/
theorem exists_prescribed_pants_marked_core
    (ell₀ ell₁ ell₂ : ℝ) (h₀ : 0 < ell₀) (h₁ : 0 ≤ ell₁) (h₂ : 0 ≤ ell₂) :
    ∃ (Γ : Subgroup SL(2, ℝ)) (f : FreeGroup Bool ≃* Γ),
      ∃ _ : DiscreteTopology Γ, ∃ _ : IsCancelSMul Γ ℍ,
      let G := effectiveReflectionDeck Γ
      (∀ i : Fin 3,
        let L : Fin 3 → ℝ := ![ell₀, ell₁, ell₂]
        let A := (f (prescribedPantsEndWords i)).val
        |Matrix.trace A.val| = 2 * Real.cosh (L i / 2) ∧
          (0 < L i → translationLength A = L i) ∧
          (L i = 0 → A.val.IsParabolic) ∧
          (∀ (g : Γ) (m : ℕ), 2 ≤ m → g ^ m ≠ f (prescribedPantsEndWords i)) ∧
          (∀ K : Set (OrbitSurface Γ), IsCompact K →
            ∃ z : ℍ, ∃ q : Path z (f (prescribedPantsEndWords i) • z),
              ∀ t, OrbitSurface.projection Γ (q t) ∉ K)) ∧
      ∃ B : WP.External.HyperbolicPacking.BorderedGeometry.{0, 0},
        B.surface.domain = CoreCover.coreDomain G ∧ B.surface.Γ = PrimitiveAxisBridge.DeckGroup Γ ∧
        B.negativeEuler = 1 ∧ B.surface.area univ = ENNReal.ofReal (2 * Real.pi) ∧
        B.cusps = Nat.card (ParabolicCuspClass Γ) ∧
        B.boundaries =
          Nat.card (ConnectedComponents (boundary Γ (CoreCover.coreDomain G))) ∧
        B.genus = 0 ∧ B.cusps + B.boundaries = 3 := by
  obtain ⟨R₀, R₁, r, x, hR₀, hR₁, hr, hRing, hxInner, hxOuter, _, _, hT₀, hT₁, hT₂⟩ :=
    exists_semicircle_reflection_pants_lengths ell₀ ell₁ ell₂ h₀ h₁ h₂
  let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
  let A := prescribedPantsMirrorPairs R₀ R₁ r x hR₀ hR₁ hr
  have hDisjoint := prescribedPantsMirrorFrames_disjoint R₀ R₁ r x hR₀ hR₁ hr hRing hxInner hxOuter
  obtain ⟨o, ho⟩ := prescribedPantsMirrorFrames_nonempty R₀ R₁ r x hR₀ hR₁ hr hRing hxInner
  obtain ⟨hA₀, hA₁, hA₂⟩ := prescribedPantsMirrorPairs_readout R₀ R₁ r x hR₀ hR₁ hr
  let Γ := finiteReflectionChamberEvenGroup P o ho
  obtain ⟨hD, hF, _⟩ := finiteReflectionChamberEvenGroup_geometry P hDisjoint o ho
  let : DiscreteTopology Γ := hD
  let : IsCancelSMul Γ ℍ := hF
  obtain ⟨f, hf⟩ := prescribed_pants_marking_of_mirror_pairs P o ho hDisjoint A hA₀ hA₁ hA₂
  obtain ⟨U, hOpen, hAway, hComp, hEscape⟩ :=
    prescribedPantsReflectionChamber_separated_escaping_regions R₀ R₁ r x hR₀ hR₁ hr hRing
      hxInner hxOuter o ho
  refine ⟨Γ, f, hD, hF, ?_,
    effectiveReflectionDeck_genus_zero_of_separated_ends Γ f U hOpen hAway hComp hEscape⟩
  intro i
  have hTrace : |Matrix.trace (A i).val| = 2 * Real.cosh (![ell₀, ell₁, ell₂] i / 2) := by
    fin_cases i
    · change |Matrix.trace (-semicircleReflectionPair 0 0 R₀ R₁ hR₀.ne' hR₁.ne').val| =
        2 * Real.cosh (ell₀ / 2)
      simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg] using hT₀
    · exact hT₁
    · change |Matrix.trace (-semicircleReflectionPair x 0 r R₁ hr.ne' hR₁.ne').val| =
        2 * Real.cosh (ell₂ / 2)
      simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg] using hT₂
  have ht : |Matrix.trace (f (prescribedPantsEndWords i)).val.val| =
      2 * Real.cosh (![ell₀, ell₁, ell₂] i / 2) := by rw [hf i, hTrace]
  refine ⟨ht, fun hp => translationLength_eq_prescribed_trace _ _ hp ht, ?_, ?_, ?_⟩
  · intro hz
    apply actual_deck_parabolic_of_abs_trace_eq_two Γ (f (prescribedPantsEndWords i))
    · exact fun he => prescribedPantsEndWords_ne_one i (f.injective (he.trans (map_one f).symm))
    · rw [ht, hz, zero_div, Real.cosh_zero, mul_one]
  · intro g m hm he
    have hE : (f.symm g) ^ m = prescribedPantsEndWords i := by
      simpa only [map_pow, f.symm_apply_apply] using congrArg f.symm he
    exact prescribedPantsEndWords_no_proper_power i (f.symm g) m hm hE
  · obtain ⟨d, hd, hc⟩ :=
      prescribedPantsMirrorPairs_escaping_circuits R₀ R₁ r x hR₀ hR₁ hr hRing hxInner hxOuter o ho i
    have he : d = f (prescribedPantsEndWords i) := Subtype.ext (hd.trans (hf i).symm)
    exact he ▸ hc

end WP.V5.Local.BorderedSource
