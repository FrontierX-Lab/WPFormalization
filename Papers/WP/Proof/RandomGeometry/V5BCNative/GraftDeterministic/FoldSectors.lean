import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.CodeTileInteriors
import Papers.WP.Proof.RandomGeometry.V5BCNative.CanonicalGraftAtlas.Atlas

/-! Signed fold exteriors in the normalized atlas of the original graft. -/
noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot RootForestGeometry CanonicalGraftAtlas GraftRealizationProposal
open CyclicReroot WP.V5.Brownian.BC.Geometry OpeningHead SideDevelopment WP.V5.Local

abbrev GraftFoldIndex (g : GraftedData) := {v : GraftVertex g // graftLeaf g v}

def graftFoldSide (s : Bool) : Fin 3 := if s then 1 else 2

theorem graftFoldSide_ne_zero (s : Bool) : graftFoldSide s ≠ 0 := by
  cases s <;> decide

private theorem graftFoldSide_injective : Function.Injective graftFoldSide := by
  intro s t h
  cases s <;> cases t <;> simp_all [graftFoldSide]

private def movedSet (r : PSL2) (A : Set ℍ) : Set ℍ := (fun z : ℍ => r • z) '' A

private theorem movedSet_mul (r u : PSL2) (A : Set ℍ) :
    movedSet (r*u) A = movedSet r (movedSet u A) := by
  simp only [movedSet,Set.image_image,mul_smul]

private theorem movedSet_disjoint (r : PSL2) {A B : Set ℍ} (h : Disjoint A B) :
    Disjoint (movedSet r A) (movedSet r B) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have he' := MulAction.injective r he
  exact disjoint_left.mp h hz (he' ▸ hw)

private theorem movedSet_mono (r : PSL2) {A B : Set ℍ} (h : A ⊆ B) :
    movedSet r A ⊆ movedSet r B :=
  Set.image_mono h

def graftFoldExterior (g : GraftedData) (v : GraftFoldIndex g) (s : Bool) : Set ℍ :=
  movedSet ((canonicalGraftAtlas g).chart v.val) (developedSideExterior (graftFoldSide s))

theorem isOpen_graftFoldExterior (g : GraftedData) (v : GraftFoldIndex g) (s : Bool) :
    IsOpen (graftFoldExterior g v s) :=
  (Homeomorph.smul ((canonicalGraftAtlas g).chart v.val)).isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)

private def patchAtlas (g : GraftedData) := canonicalCodeAtlas (patchCode g)

private def childAtlas (g : GraftedData) (p : BlackPort g.patch) :=
  canonicalCodeAtlas (g.children p)

private def attachPrefix (g : GraftedData) (p : BlackPort g.patch) : PSL2 :=
  (patchAtlas g).chart (blackStub g p) * developingStep 0 0 0

private theorem patchStub_leaf (g : GraftedData) (p : BlackPort g.patch) :
    IsLeaf (patchCode g) (blackStub g p) := by
  exact actual_vertexAngles_leaf ⟨g.patch.shape,g.angles⟩ p.val

private theorem patchStub_injective (g : GraftedData) : Function.Injective (blackStub g) := by
  intro p q h
  apply Subtype.ext
  exact Sum.inr.inj ((vertexPartitionEquiv _).injective ((vertexIndexEquiv _).injective h))

private theorem patchStub_ne_real (g : GraftedData) (p : BlackPort g.patch)
    (j : InteriorIndex g.patch) : blackStub g p ≠ patchVertex g j := by
  intro h
  have h' := (vertexPartitionEquiv _).injective ((vertexIndexEquiv
    (⟨g.patch.shape,g.angles⟩ : FiniteTree)).injective h)
  change Sum.inr p.val = Sum.map id (redPieceLeaf g.patch) j at h'
  rcases j with j | j
  · cases h'
  · cases hc : g.patch.redLeaf with
    | none =>
      have hEmpty : Empty := by simpa [RedPiece,hc] using j
      exact hEmpty.elim
    | some q =>
      have h' := Sum.inr.inj h'
      have he : q = p.val := by simpa only [redPieceLeaf,hc,Option.getD_some] using h'.symm
      exact p.property (hc.trans (congrArg some he))

private def patchTerminal (g : GraftedData) (v : Vertex (patchCode g)) : Set ℍ :=
  movedSet ((patchAtlas g).chart v) (developedSideInterior 0)

private def childTerminal (g : GraftedData) (p : BlackPort g.patch)
    (v : RealChildVertex (g.children p)) : Set ℍ :=
  movedSet ((childAtlas g p).chart v.val) (developedSideInterior 0)

private theorem childTerminal_inside_stub (g : GraftedData) (p : BlackPort g.patch)
    (v : RealChildVertex (g.children p)) :
    movedSet (attachPrefix g p) (childTerminal g p v) ⊆ patchTerminal g (blackStub g p) := by
  rcases v with ⟨⟨a,h⟩,ha⟩
  cases a with
  | none => exact (ha rfl).elim
  | some a =>
    rintro z ⟨_,⟨w,hw,rfl⟩,rfl⟩
    have hOut := actual_developed_inner_tree_in_root_half_disk (childAtlas g p) a h hw
    have hIn := (developed_step_crosses_exterior 0 0 0 _).mpr hOut
    exact ⟨_,hIn,(mul_smul _ _ _).symm⟩

private def baseFoldSector (g : GraftedData) (v : GraftVertex g) (s : Bool) : Set ℍ :=
  movedSet (baseChart g v) (developedSideExterior (graftFoldSide s))

private theorem baseFoldSector_patch (g : GraftedData) (i : InteriorIndex g.patch) (s : Bool) :
    baseFoldSector g (.inl i) s ⊆ patchTerminal g (patchVertex g i) :=
  movedSet_mono _ (developed_exterior_inside_other_side (graftFoldSide_ne_zero s))

private theorem baseFoldSector_child (g : GraftedData) (p : BlackPort g.patch)
    (v : RealChildVertex (g.children p)) (s : Bool) :
    baseFoldSector g (.inr ⟨p,v⟩) s ⊆ movedSet (attachPrefix g p) (childTerminal g p v) := by
  change movedSet (attachPrefix g p * (childAtlas g p).chart v.val) _ ⊆ _
  rw [movedSet_mul]
  exact movedSet_mono _ (movedSet_mono _
    (developed_exterior_inside_other_side (graftFoldSide_ne_zero s)))

private theorem distinct_baseFoldSector (g : GraftedData) (v w : GraftVertex g)
    (hv : graftLeaf g v) (hw : graftLeaf g w) (hne : v ≠ w) (s t : Bool) :
    Disjoint (baseFoldSector g v s) (baseFoldSector g w t) := by
  rcases v with i | ⟨p,a⟩ <;> rcases w with j | ⟨q,b⟩
  · have h : patchVertex g i ≠ patchVertex g j := fun he =>
      hne (congrArg Sum.inl ((interiorGeometricVertex g.patch g.angles).injective he))
    exact (actual_developed_terminal_regions_disjoint (patchAtlas g) hv hw h).mono
      (baseFoldSector_patch g i s) (baseFoldSector_patch g j t)
  · exact (actual_developed_terminal_regions_disjoint (patchAtlas g) hv (patchStub_leaf g q)
        (patchStub_ne_real g q i).symm).mono (baseFoldSector_patch g i s)
      ((baseFoldSector_child g q b t).trans (childTerminal_inside_stub g q b))
  · exact (actual_developed_terminal_regions_disjoint (patchAtlas g) (patchStub_leaf g p) hw
        (patchStub_ne_real g p j)).mono
      ((baseFoldSector_child g p a s).trans (childTerminal_inside_stub g p a))
      (baseFoldSector_patch g j t)
  · by_cases h : p = q
    · subst q
      have h' : a.val ≠ b.val := by
        intro hh
        exact hne (congrArg (fun x : RealChildVertex (g.children p) =>
          (Sum.inr ⟨p,x⟩ : GraftVertex g)) (Subtype.ext hh))
      exact (movedSet_disjoint (attachPrefix g p)
        (actual_developed_terminal_regions_disjoint (childAtlas g p) hv hw h')).mono
        (baseFoldSector_child g p a s) (baseFoldSector_child g p b t)
    · exact (actual_developed_terminal_regions_disjoint (patchAtlas g) (patchStub_leaf g p)
        (patchStub_leaf g q) ((patchStub_injective g).ne h)).mono
        ((baseFoldSector_child g p a s).trans (childTerminal_inside_stub g p a))
        ((baseFoldSector_child g q b t).trans (childTerminal_inside_stub g q b))

private theorem graftFoldExterior_eq (g : GraftedData) (v : GraftFoldIndex g) (s : Bool) :
    graftFoldExterior g v s =
      movedSet (baseChart g (.inl g.mark.1))⁻¹ (baseFoldSector g v.val s) := by
  exact movedSet_mul _ _ _

/-- Two different signed leaf folds have disjoint actual open exteriors. -/
theorem pairwise_graftFoldExterior (g : GraftedData) :
    Pairwise (fun (u v : GraftFoldIndex g × Bool) =>
      Disjoint (graftFoldExterior g u.1 u.2) (graftFoldExterior g v.1 v.2)) := by
  rintro ⟨u,s⟩ ⟨v,t⟩ h
  rw [graftFoldExterior_eq,graftFoldExterior_eq]
  apply movedSet_disjoint
  by_cases hUV : u.val = v.val
  · have h' : u = v := Subtype.ext hUV
    subst v
    have hst : s ≠ t := fun he => h (Prod.ext rfl he)
    have hSide := graftFoldSide_injective.ne hst
    apply movedSet_disjoint
    apply disjoint_left.mpr
    intro z hz ht
    have hi := developed_exterior_inside_other_side hSide hz
    change 0 < ((sideFrame (graftFoldSide t))⁻¹ • z).re at hi
    change ((sideFrame (graftFoldSide t))⁻¹ • z).re < 0 at ht
    exact (not_lt_of_ge hi.le) ht
  · exact distinct_baseFoldSector g u.val v.val u.property v.property hUV s t

private theorem baseFoldSector_avoids_patch_tile (g : GraftedData) (v : GraftFoldIndex g)
    (j : InteriorIndex g.patch) (s : Bool) :
    Disjoint (baseFoldSector g v.val s)
      (movedSet ((patchAtlas g).chart (patchVertex g j)) developedTriangleInterior) := by
  obtain ⟨v,hv⟩ := v
  rcases v with i | ⟨p,a⟩
  · by_cases h : i = j
    · subst i
      apply movedSet_disjoint
      apply disjoint_left.mpr
      intro z hz hi
      have hi' := hi (graftFoldSide s)
      change 0 < ((sideFrame (graftFoldSide s))⁻¹ • z).re at hi'
      change ((sideFrame (graftFoldSide s))⁻¹ • z).re < 0 at hz
      exact (not_lt_of_ge hi'.le) hz
    · have he := (interiorGeometricVertex g.patch g.angles).injective.ne h
      exact (actual_developed_terminal_region_avoids_tile (patchAtlas g) hv he).mono_left
        (baseFoldSector_patch g i s)
  · exact (actual_developed_terminal_region_avoids_tile (patchAtlas g) (patchStub_leaf g p)
      (patchStub_ne_real g p j)).mono_left
      ((baseFoldSector_child g p a s).trans (childTerminal_inside_stub g p a))

/-- The interior of the original marked triangle in the canonical atlas
is disjoint from every actual signed fold exterior. -/
theorem graftFoldExterior_avoids_marked_triangle (g : GraftedData) (v : GraftFoldIndex g)
    (s : Bool) : Disjoint (graftFoldExterior g v s) developedTriangleInterior := by
  rw [graftFoldExterior_eq]
  let A := baseChart g (.inl g.mark.1)
  have h := movedSet_disjoint A⁻¹ (baseFoldSector_avoids_patch_tile g v g.mark.1 s)
  change Disjoint _ (movedSet A⁻¹ (movedSet A developedTriangleInterior)) at h
  rw [←movedSet_mul,inv_mul_cancel] at h
  simpa [movedSet,A] using h

/-- The open actual triangle in the normalized graft development. -/
def graftTriangleInterior (g : GraftedData) (v : GraftVertex g) : Set ℍ :=
  movedSet ((canonicalGraftAtlas g).chart v) developedTriangleInterior

theorem isOpen_graftTriangleInterior (g : GraftedData) (v : GraftVertex g) :
    IsOpen (graftTriangleInterior g v) :=
  (Homeomorph.smul ((canonicalGraftAtlas g).chart v)).isOpenMap _
    isOpen_developedTriangleInterior

private def baseTriangleInterior (g : GraftedData) (v : GraftVertex g) : Set ℍ :=
  movedSet (baseChart g v) developedTriangleInterior

private theorem childTile_inside_stub (g : GraftedData) (p : BlackPort g.patch)
    (v : RealChildVertex (g.children p)) :
    baseTriangleInterior g (.inr ⟨p,v⟩) ⊆ patchTerminal g (blackStub g p) := by
  change movedSet (attachPrefix g p * (childAtlas g p).chart v.val) _ ⊆ _
  rw [movedSet_mul]
  have h : developedTriangleInterior ⊆ developedSideInterior 0 := fun _ hz => hz 0
  exact (movedSet_mono _ (movedSet_mono _ h)).trans
    (childTerminal_inside_stub g p v)

private theorem disjoint_same_chart_tile_foldSide (s : Bool) :
    Disjoint (developedSideExterior (graftFoldSide s)) developedTriangleInterior := by
  apply disjoint_left.mpr
  intro z hz hi
  have hi' := hi (graftFoldSide s)
  change 0 < ((sideFrame (graftFoldSide s))⁻¹ • z).re at hi'
  change ((sideFrame (graftFoldSide s))⁻¹ • z).re < 0 at hz
  exact (not_lt_of_ge hi'.le) hz

private theorem baseFoldSector_avoids_child_tile (g : GraftedData) (v : GraftFoldIndex g)
    (p : BlackPort g.patch) (a : RealChildVertex (g.children p)) (s : Bool) :
    Disjoint (baseFoldSector g v.val s) (baseTriangleInterior g (.inr ⟨p,a⟩)) := by
  classical
  obtain ⟨v,hv⟩ := v
  rcases v with i | ⟨q,b⟩
  · exact (actual_developed_terminal_regions_disjoint (patchAtlas g) hv (patchStub_leaf g p)
        (patchStub_ne_real g p i).symm).mono
      (baseFoldSector_patch g i s) (childTile_inside_stub g p a)
  · by_cases hpq : q = p
    · subst q
      change Disjoint (movedSet (attachPrefix g p * (childAtlas g p).chart b.val) _)
        (movedSet (attachPrefix g p * (childAtlas g p).chart a.val) _)
      rw [movedSet_mul,movedSet_mul]
      apply movedSet_disjoint
      by_cases hab : b = a
      · subst b
        exact movedSet_disjoint _ (disjoint_same_chart_tile_foldSide s)
      · have h := actual_developed_terminal_region_avoids_tile (childAtlas g p) hv
          (fun he => hab (Subtype.ext he))
        exact h.mono_left (movedSet_mono _
          (developed_exterior_inside_other_side (graftFoldSide_ne_zero s)))
    · exact (actual_developed_terminal_regions_disjoint (patchAtlas g) (patchStub_leaf g q)
        (patchStub_leaf g p) ((patchStub_injective g).ne hpq)).mono
        ((baseFoldSector_child g q b s).trans (childTerminal_inside_stub g q b))
        (childTile_inside_stub g p a)

/-- Every actual graft tile interior lies outside the exteriors of the
original signed leaf folds. -/
theorem graftFoldExterior_avoids_triangle (g : GraftedData) (u : GraftFoldIndex g)
    (v : GraftVertex g) (s : Bool) :
    Disjoint (graftFoldExterior g u s) (graftTriangleInterior g v) := by
  rw [graftFoldExterior_eq]
  have h : graftTriangleInterior g v =
      movedSet (baseChart g (.inl g.mark.1))⁻¹ (baseTriangleInterior g v) :=
    movedSet_mul _ _ _
  rw [h]
  apply movedSet_disjoint
  rcases v with i | ⟨p,a⟩
  · exact baseFoldSector_avoids_patch_tile g u i s
  · exact baseFoldSector_avoids_child_tile g u p a s

/-- Distinct actual triangles in the canonical graft atlas have disjoint
interiors before taking the orbit quotient. -/
theorem pairwise_graftTriangleInterior (g : GraftedData) :
    Pairwise (fun v w => Disjoint (graftTriangleInterior g v) (graftTriangleInterior g w)) := by
  classical
  have h (v : GraftVertex g) : graftTriangleInterior g v =
      movedSet (baseChart g (.inl g.mark.1))⁻¹ (baseTriangleInterior g v) := movedSet_mul _ _ _
  intro v w hne
  rw [h,h]
  apply movedSet_disjoint
  rcases v with i | ⟨p,a⟩ <;> rcases w with j | ⟨q,b⟩
  · exact actual_code_triangle_interiors_disjoint (patchAtlas g)
      (fun he => hne (congrArg Sum.inl ((interiorGeometricVertex g.patch g.angles).injective he)))
  · exact ((actual_developed_terminal_region_avoids_tile (patchAtlas g) (patchStub_leaf g q)
      (patchStub_ne_real g q i)).mono_left (childTile_inside_stub g q b)).symm
  · exact (actual_developed_terminal_region_avoids_tile (patchAtlas g) (patchStub_leaf g p)
      (patchStub_ne_real g p j)).mono_left (childTile_inside_stub g p a)
  · by_cases h : p = q
    · subst q
      change Disjoint (movedSet (attachPrefix g p * (childAtlas g p).chart a.val) _)
        (movedSet (attachPrefix g p * (childAtlas g p).chart b.val) _)
      rw [movedSet_mul,movedSet_mul]
      exact movedSet_disjoint _ (actual_code_triangle_interiors_disjoint (childAtlas g p)
        (fun he => hne (congrArg (fun x : RealChildVertex (g.children p) =>
           (Sum.inr ⟨p,x⟩ : GraftVertex g)) (Subtype.ext he))))
    · exact (actual_developed_terminal_regions_disjoint (patchAtlas g) (patchStub_leaf g p)
        (patchStub_leaf g q) ((patchStub_injective g).ne h)).mono
        (childTile_inside_stub g p a) (childTile_inside_stub g q b)

end WP.V5.Brownian.BC.GraftDeterministic
