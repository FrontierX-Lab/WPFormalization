import Papers.WP.Proof.Geometry.ActualConvexBoundaryStabilizers

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open Axial Axial.Classification Axial.Uniqueness PrimitiveAxisBridge
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicBoundary

/-- A whole real axis contained in the normalized axis has its genuine compactified diameter. -/
lemma diameter_of_axis_range (M : SL(2, ℝ))
    (h : ∀ t : ℝ, M • axis t ∈ range axis) :
    ∀ t : unitInterval, (axisCurve M t).im = 0 := by
  have hz (u : ℝ) : (M • axis u).re = 0 :=
    (Axial.Uniqueness.mem_range_axis_iff _).mp (h u)
  have hp (u : ℝ) :
      M 0 0 * M 1 0 * Real.exp u ^ 2 + M 0 1 * M 1 1 = 0 := by
    have he : M 0 0 * M 1 0 * Real.exp u + M 0 1 * M 1 1 / Real.exp u = 0 := by
      rw [← HyperbolicCollar.smul_axis_re_div_im, hz u, zero_div]
    have hh := congrArg (fun x : ℝ => x * Real.exp u) he
    simpa only [add_mul, div_mul_cancel₀ _ (Real.exp_ne_zero _), zero_mul, pow_two,
      mul_assoc] using hh
  have hne : Real.exp (0 : ℝ) ^ 2 ≠ Real.exp (1 : ℝ) ^ 2 := by
    intro he
    have hh := Real.exp_injective
      ((sq_eq_sq₀ (Real.exp_pos 0).le (Real.exp_pos 1).le).mp he)
    norm_num at hh
  have ha : M 0 0 * M 1 0 = 0 := by
    have hh : (M 0 0 * M 1 0) * (Real.exp 0 ^ 2 - Real.exp 1 ^ 2) = 0 := by
      linear_combination hp 0 - hp 1
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)
  have hb : M 0 1 * M 1 1 = 0 := by
    simpa only [ha, zero_mul, zero_add] using hp 0
  intro t
  rw [axisCurve_im, ha, hb]
  simp

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Boundary raw axes with a common projected point give the original unoriented class relation. -/
theorem boundary_axes_same_class (C : Set ℍ) (hInv : Invariant Γ C)
    (hgeo : LocallyGeodesicBoundary C)
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : range u.axis ⊆ frontier C) (hv : range v.axis ⊆ frontier C)
    (hmeet : (OrbitSurface.projection Γ '' range u.axis ∩
      OrbitSurface.projection Γ '' range v.axis).Nonempty) :
    Classes.classOf Γ u = Classes.classOf Γ v := by
  let γ := (deckEquiv Γ).symm u.deck
  let δ := (deckEquiv Γ).symm v.deck
  have hdu : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hdv : v.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hγ := representedAxis_hyperbolic Γ u γ hdu
  have hδ := representedAxis_hyperbolic Γ v δ hdv
  let P := conjugator γ hγ
  let R := conjugator δ hδ
  have hru : range u.axis = range (conjugateAxis P) := representedAxis_range_eq Γ u γ hγ hdu
  have hrv : range v.axis = range (conjugateAxis R) := representedAxis_range_eq Γ v δ hδ hdv
  have hP : range (conjugateAxis P) ⊆ frontier C := hru ▸ hu
  have hR : range (conjugateAxis R) ⊆ frontier C := hrv ▸ hv
  rw [hru, hrv] at hmeet
  obtain ⟨z, ⟨_, ⟨s, rfl⟩, hs⟩, ⟨_, ⟨t, rfl⟩, ht⟩⟩ := hmeet
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp (ht.trans hs.symm)
  have hline := boundaryLine_eq_of_meet C hgeo (b * R) P
    (smul_boundaryLine Γ C hInv R hR b) hP
    ⟨conjugateAxis P s,
      ⟨t, by simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using hb⟩,
      mem_range_self s⟩
  let M : SL(2, ℝ) := P⁻¹ * b * R
  have hdiam : ∀ t : unitInterval, (axisCurve M t).im = 0 := by
    apply diameter_of_axis_range
    intro r
    obtain ⟨w, hw⟩ := hline ▸ mem_range_self (f := conjugateAxis (b * R)) r
    refine ⟨w, ?_⟩
    simpa only [M, conjugateAxis, mul_smul, inv_smul_smul] using
      congrArg (fun z : ℍ => P⁻¹ • z) hw
  have hpγ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ := by
    intro η m hm he
    apply u.primitive (deckEquiv Γ η) m hm
    rw [← map_pow, he, ← hdu]
  have hpδ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ := by
    intro η m hm he
    apply v.primitive (deckEquiv Γ η) m hm
    rw [← map_pow, he, ← hdv]
  obtain ⟨b, hb | hb⟩ := FreeLoops.conjugateOrInverse_of_coincident_axes
    Γ γ δ hγ hδ hpγ hpδ b hdiam
  · apply (Classes.class_eq_iff Γ u v).mpr
    refine ⟨deckEquiv Γ b, Or.inl ?_⟩
    rw [hdu, hdv, hb, map_mul, map_mul, map_inv]
  · apply (Classes.class_eq_iff Γ u v).mpr
    refine ⟨deckEquiv Γ b, Or.inr ?_⟩
    rw [hdu, hdv, hb, map_mul, map_mul, map_inv, map_inv]

/-- A boundary class is selected by its actual ambient trace, without a spectral cutoff. -/
def BoundaryPrimitiveClass (C : Set ℍ) :=
  {c : Classes.Primitive Γ // Classes.trace Γ c ⊆ frontier (imageDomain Γ C)}

def classAxisFrame (c : Classes.Primitive Γ) : SL(2, ℝ) :=
  conjugator ((deckEquiv Γ).symm (Classes.representative Γ c).deck)
    (representedAxis_hyperbolic Γ _ _
      ((deckEquiv Γ).apply_symm_apply (Classes.representative Γ c).deck).symm)

omit [DiscreteTopology Γ] in
lemma classAxisFrame_range (c : Classes.Primitive Γ) :
    range (Classes.representative Γ c).axis = range (conjugateAxis (classAxisFrame Γ c)) :=
  representedAxis_range_eq Γ _ _ _
    ((deckEquiv Γ).apply_symm_apply (Classes.representative Γ c).deck).symm

omit [DiscreteTopology Γ] in
lemma boundary_class_frame_subset (C : Set ℍ) (hInv : Invariant Γ C)
    (c : BoundaryPrimitiveClass Γ C) :
    range (conjugateAxis (classAxisFrame Γ c.val)) ⊆ frontier C := by
  rw [← classAxisFrame_range]
  intro z hz
  rw [← preimage_frontier Γ C hInv]
  exact c.property ⟨z, hz, rfl⟩

/-- This point lies on the actual trace of the original representative's class. -/
def boundaryClassPoint (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (c : BoundaryPrimitiveClass Γ C) : boundary Γ C :=
  boundaryProjection Γ C hInv hc
    (boundaryLineParam C (classAxisFrame Γ c.val) (boundary_class_frame_subset Γ C hInv c) 0)

def boundaryClassComponent (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (c : BoundaryPrimitiveClass Γ C) : ConnectedComponents (boundary Γ C) :=
  ConnectedComponents.mk (boundaryClassPoint Γ C hInv hc c)

omit [DiscreteTopology Γ] in
lemma boundaryClassTrace_component (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (c : BoundaryPrimitiveClass Γ C) :
    {z : boundary Γ C | z.val.val ∈ Classes.trace Γ c.val} =
      connectedComponent (boundaryClassPoint Γ C hInv hc c) := by
  rw [← boundaryLineTrace_eq_component Γ C hInv hc hgeo _
    (boundary_class_frame_subset Γ C hInv c) (boundaryClassPoint Γ C hInv hc c)
    ⟨_, mem_range_self 0, rfl⟩]
  ext z
  rw [boundaryLineTrace_mem_iff Γ C hInv hc _ (boundary_class_frame_subset Γ C hInv c)]
  change z.val.val ∈ OrbitSurface.projection Γ '' range (Classes.representative Γ c.val).axis ↔ _
  rw [classAxisFrame_range]
  simp only [mem_image, mem_range, exists_exists_eq_and]

lemma boundaryClassComponent_injective (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) :
    Function.Injective (boundaryClassComponent Γ C hInv hc) := by
  intro c d he
  have he' := ConnectedComponents.coe_eq_coe.mp he
  have hz : (boundaryClassPoint Γ C hInv hc c).val.val ∈ Classes.trace Γ d.val := by
    change boundaryClassPoint Γ C hInv hc c ∈ {z | z.val.val ∈ Classes.trace Γ d.val}
    rw [boundaryClassTrace_component Γ C hInv hc hgeo d, ← he']
    exact mem_connectedComponent
  apply Subtype.ext
  rw [← Classes.class_representative Γ c.val, ← Classes.class_representative Γ d.val]
  apply boundary_axes_same_class Γ C hInv hgeo
  · intro z hz'
    rw [← preimage_frontier Γ C hInv]
    exact c.property ⟨z, hz', rfl⟩
  · intro z hz'
    rw [← preimage_frontier Γ C hInv]
    exact d.property ⟨z, hz', rfl⟩
  · refine ⟨(boundaryClassPoint Γ C hInv hc c).val.val, ?_, hz⟩
    change boundaryClassPoint Γ C hInv hc c ∈ {z | z.val.val ∈ Classes.trace Γ c.val}
    rw [boundaryClassTrace_component Γ C hInv hc hgeo c]
    exact mem_connectedComponent

lemma boundaryClassComponent_surjective (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    Function.Surjective (boundaryClassComponent Γ C hInv hc) := by
  intro k
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe k
  obtain ⟨w, hw⟩ := (boundaryProjection_openQuotient Γ C hInv hc).surjective z
  obtain ⟨P, hwP, hP⟩ := normalized_complete_boundary C hgeo w w.property
  obtain ⟨u, hu⟩ := exists_boundary_primitiveAxis Γ C hInv hc hgeo hQ P hP
  have hc' : Classes.trace Γ (Classes.classOf Γ u) ⊆ frontier (imageDomain Γ C) := by
    rw [Classes.trace_classOf, hu]
    rintro _ ⟨x, hx, rfl⟩
    rw [← mem_preimage, preimage_frontier Γ C hInv]
    exact hP hx
  let c : BoundaryPrimitiveClass Γ C := ⟨Classes.classOf Γ u, hc'⟩
  refine ⟨c, ?_⟩
  apply ConnectedComponents.coe_eq_coe'.mpr
  have hz : z.val.val ∈ Classes.trace Γ c.val := by
    change z.val.val ∈ Classes.trace Γ (Classes.classOf Γ u)
    rw [Classes.trace_classOf, hu]
    exact ⟨w, hwP, congrArg (fun x : boundary Γ C => x.val.val) hw⟩
  have hz' : z ∈ connectedComponent (boundaryClassPoint Γ C hInv hc c) := by
    rw [← boundaryClassTrace_component Γ C hInv hc hgeo c]
    exact hz
  rw [← connectedComponent_eq hz']
  exact mem_connectedComponent

/-- Exact boundary components and exact original primitive boundary classes. -/
def boundaryComponentsEquivPrimitive (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    ConnectedComponents (boundary Γ C) ≃ BoundaryPrimitiveClass Γ C :=
  (Equiv.ofBijective (boundaryClassComponent Γ C hInv hc)
    ⟨boundaryClassComponent_injective Γ C hInv hc hgeo,
      boundaryClassComponent_surjective Γ C hInv hc hgeo hQ⟩).symm

end WP.Geometry.HyperbolicModel.ConvexDomain
