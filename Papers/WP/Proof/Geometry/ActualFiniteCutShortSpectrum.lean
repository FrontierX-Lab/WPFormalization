import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives
import Papers.WP.Proof.Geometry.FiniteAreaPrimitiveSpectrum

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial Axial.Uniqueness
open WP.External.HyperbolicPacking

/-- A specified actual conjugator sends an axis point to the other genuine axis,
including the inverse/orientation-reversing class relation. -/
lemma conjugate_axis_zero_mem_range (g k c : SL(2, ℝ)) (a b : ℝ → ℍ)
    (ha : Isometry a) (hb : Isometry b) (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q)
    (hg : ∀ t, g • a t = a (t + P)) (hk : ∀ t, k • b t = b (t + Q))
    (hrel : k = c * g * c⁻¹ ∨ k = c * g⁻¹ * c⁻¹) : c • a 0 ∈ range b := by
  rcases hrel with hrel | hrel
  · have hca : Isometry (fun t => c • a t) := (isometry_smul ℍ c).comp ha
    have ht (t : ℝ) : k • (c • a t) = c • a (t + P) := by
      rw [hrel, mul_smul, mul_smul, inv_smul_smul, hg]
    obtain ⟨s, hs⟩ := FreeLoops.axes_eq_shift k b (fun t => c • a t) hb hca Q P hQ hP hk ht
    exact ⟨s, by simpa only [zero_add] using (hs 0).symm⟩
  · have hneg : Isometry (fun t : ℝ => -t) := Isometry.of_dist_eq
      (fun s t => by simp only [dist_neg_neg])
    have hca : Isometry (fun t => c • a (-t)) := (isometry_smul ℍ c).comp (ha.comp hneg)
    have ht (t : ℝ) : k • (c • a (-t)) = c • a (-(t + P)) := by
      rw [hrel, mul_smul, mul_smul, inv_smul_smul, inverse_axis_translates g a P hg]
    obtain ⟨s, hs⟩ := FreeLoops.axes_eq_shift k b (fun t => c • a (-t)) hb hca Q P hQ hP hk ht
    exact ⟨s, by simpa only [neg_zero, zero_add] using (hs 0).symm⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [DiscreteTopology Δ] in
/-- Promotion retains the actual original SL deck value exactly. -/
lemma promoteInteriorCutAxis_deck_value (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup (pieceGroup Δ F z)) univ)
    (hU : range u.axis ⊆ cutComponent Δ F z) :
    (((deckEquiv Δ).symm (promoteInteriorCutAxis Δ F z u hU).deck : Δ) : SL(2, ℝ)) =
      ((deckEquiv (pieceGroup Δ F z)).symm u.deck : SL(2, ℝ)) := by
  simp only [promoteInteriorCutAxis, MulEquiv.symm_apply_apply]

omit [DiscreteTopology Δ] in
/-- An ambient conjugacy between interior axes is a true intrinsic conjugacy. -/
theorem promoteInteriorCutAxis_class_injective (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (u v : PrimitiveAxis (DeckGroup (pieceGroup Δ F z)) univ)
    (hU : range u.axis ⊆ cutComponent Δ F z) (hV : range v.axis ⊆ cutComponent Δ F z)
    (he : Classes.classOf Δ (promoteInteriorCutAxis Δ F z u hU) =
      Classes.classOf Δ (promoteInteriorCutAxis Δ F z v hV)) :
    Classes.classOf (pieceGroup Δ F z) u = Classes.classOf (pieceGroup Δ F z) v := by
  let Γ := pieceGroup Δ F z
  let g : Γ := (deckEquiv Γ).symm u.deck
  let k : Γ := (deckEquiv Γ).symm v.deck
  have hdu : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hdv : v.deck = deckEquiv Γ k := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hg (t : ℝ) : (g : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    have hh := u.translates t
    rw [hdu, deckEquiv_apply] at hh
    exact hh
  have hk (t : ℝ) : (k : SL(2, ℝ)) • v.axis t = v.axis (t + v.period) := by
    have hh := v.translates t
    rw [hdv, deckEquiv_apply] at hh
    exact hh
  obtain ⟨δ, hδ⟩ := conjugateOrInverse_pullback Δ ((Classes.class_eq_iff Δ _ _).mp he)
  have hrel : (k : SL(2, ℝ)) = (δ : SL(2, ℝ)) * g * (δ : SL(2, ℝ))⁻¹ ∨
      (k : SL(2, ℝ)) = (δ : SL(2, ℝ)) * (g : SL(2, ℝ))⁻¹ * (δ : SL(2, ℝ))⁻¹ := by
    rcases hδ with h | h
    · left
      have hh := congrArg (fun η : Δ => (η : SL(2, ℝ))) h
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, promoteInteriorCutAxis_deck_value] using hh
    · right
      have hh := congrArg (fun η : Δ => (η : SL(2, ℝ))) h
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, promoteInteriorCutAxis_deck_value] using hh
  have hpoint := conjugate_axis_zero_mem_range (g : SL(2, ℝ)) k δ u.axis v.axis u.isometry
    v.isometry u.period v.period u.period_pos v.period_pos hg hk hrel
  have hmem := mem_pieceStabilizer_of_point Δ F z δ (u.axis 0)
    (hU (mem_range_self 0)) (hV hpoint)
  let δΓ : Γ := ⟨δ, Subgroup.mem_map.mpr ⟨δ, hmem, rfl⟩⟩
  apply (Classes.class_eq_iff Γ u v).mpr
  refine ⟨deckEquiv Γ δΓ, ?_⟩
  rcases hrel with h | h
  · left
    have heΓ : k = δΓ * g * δΓ⁻¹ := Subtype.ext h
    rw [hdu, hdv]
    simpa only [map_mul, map_inv] using congrArg (deckEquiv Γ) heΓ
  · right
    have heΓ : k = δΓ * g⁻¹ * δΓ⁻¹ := Subtype.ext h
    rw [hdu, hdv]
    simpa only [map_mul, map_inv] using congrArg (deckEquiv Γ) heΓ

/-- The ambient primitive class map is defined only for the proved interior class subtype. -/
def interiorCutPrimitiveImage (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) (c : InteriorCutPrimitive Δ F z) : Classes.Primitive Δ :=
  Classes.classOf Δ (promoteInteriorCutAxis Δ F z
    (Classes.representative (pieceGroup Δ F z) c.val)
    (interiorCutPrimitive_axis_subset Δ F z hz c))

lemma interiorCutPrimitiveImage_length (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) (c : InteriorCutPrimitive Δ F z) :
    Classes.length Δ (interiorCutPrimitiveImage Δ F z hz c) =
      Classes.length (pieceGroup Δ F z) c.val :=
  Classes.length_classOf Δ _

theorem interiorCutPrimitiveImage_injective (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) : Function.Injective (interiorCutPrimitiveImage Δ F z hz) := by
  intro c d he
  apply Subtype.ext
  have hh := promoteInteriorCutAxis_class_injective Δ F z
    (Classes.representative (pieceGroup Δ F z) c.val)
    (Classes.representative (pieceGroup Δ F z) d.val)
    (interiorCutPrimitive_axis_subset Δ F z hz c) (interiorCutPrimitive_axis_subset Δ F z hz d) he
  simpa only [Classes.class_representative] using hh

/-- The true ambient finite short spectrum controls just the interior classes. -/
theorem finite_interiorCut_short_classes (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F) (L : ℝ) :
    Set.Finite {c : InteriorCutPrimitive Δ F z | Classes.length (pieceGroup Δ F z) c.val ≤ L} := by
  apply Set.Finite.of_injOn (f := interiorCutPrimitiveImage Δ F z hz)
    (t := {d : Classes.Primitive Δ | Classes.length Δ d ≤ L})
  · intro c hc
    change Classes.length Δ (interiorCutPrimitiveImage Δ F z hz c) ≤ L
    rwa [interiorCutPrimitiveImage_length]
  · exact (interiorCutPrimitiveImage_injective Δ F z hz).injOn
  · exact ActualSurface.finite_short_classes_of_finite_area Δ hf L

/-- Full short-spectrum finiteness on the real closed piece: boundary finite, interior
injected into the original complete ambient finite spectrum. No uniform bound is claimed. -/
theorem finite_finiteCut_short_classes (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (L : ℝ) :
    Set.Finite {c : Classes.Primitive (pieceGroup Δ F z) |
      Classes.length (pieceGroup Δ F z) c ≤ L} := by
  have hB := finite_boundaryCutPrimitive_classes Δ F hs hd z hz
  have hI := (finite_interiorCut_short_classes Δ hf F z hz L).image Subtype.val
  apply (hB.union hI).subset
  intro c hc
  by_cases hb : Classes.trace (pieceGroup Δ F z) c ⊆
      frontier (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))
  · exact Or.inl hb
  · exact Or.inr ⟨⟨c, hb⟩, hc, rfl⟩

/-- Actual complete finite short list, constructed only after proving its exact set finite. -/
def finiteCutShortClasses (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (L : ℝ) : Finset (Classes.Primitive (pieceGroup Δ F z)) :=
  (finite_finiteCut_short_classes Δ hf F hs hd z hz L).toFinset

lemma mem_finiteCutShortClasses (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (L : ℝ) (c : Classes.Primitive (pieceGroup Δ F z)) :
    c ∈ finiteCutShortClasses Δ hf F hs hd z hz L ↔
      (Classes.representative (pieceGroup Δ F z) c).period ≤ L := Set.Finite.mem_toFinset _

end WP.Geometry.HyperbolicModel.FiniteCut
