import Papers.WP.Proof.External.Classical.ActualFramedTwistExact
import Papers.WP.Proof.External.Classical.ActualPointCutRestrictionSequence
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-!
# An arbitrary line twist of a finite point quotient

Choose one frame around each point and remove the other support points.
The direct image is zero on pairwise overlaps of different indices, so
the chosen identifications glue including at fat and nonrational points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Gluing WP.AlgebraicGeometry
open WP.AlgebraicGeometry.CurveGenus

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

private theorem isolated_point_topology (C : SurfacePointCut q) :
    DiscreteTopology ↥C.terminal := by
  let : IsFinite (C.i ≫ q) := C.finite
  let : IsAffine C.terminal := isAffine_of_isAffineHom (C.i ≫ q)
  let R := Γ(C.terminal, ⊤)
  let : Algebra K R := (affineGroundConstantsTop (C.i ≫ q)).hom.toAlgebra
  let : Module.Finite K R := C.functions_finite_rank.1
  let : IsArtinianRing R := IsArtinianRing.of_finite K R
  let : DiscreteTopology (Spec R) := inferInstanceAs (DiscreteTopology (PrimeSpectrum R))
  exact C.terminal.isoSpec.hom.isOpenEmbedding.isEmbedding.discreteTopology

private theorem hom_off_points (C : SurfacePointCut q) (A : X.Modules) (W : X.Opens)
    (h : ∀ z : C.terminal, C.i z ∉ W) : Subsingleton (HomSection X A (pointSheaf C) W) := by
  constructor
  intro f g
  ext U x
  have he : C.i ⁻¹ᵁ U.unop.left = ⊥ := by
    apply bot_unique
    intro z hz
    exact (h z (U.unop.hom.le hz)).elim
  let : Subsingleton Γ(C.terminal, C.i ⁻¹ᵁ U.unop.left) :=
    he.symm ▸ inferInstanceAs (Subsingleton Γ(C.terminal, ⊥))
  exact @Subsingleton.elim Γ(C.terminal, C.i ⁻¹ᵁ U.unop.left) this _ _

/-- Identify the actual dual twist of a point quotient with that same
quotient. The isomorphism is noncanonical but no choices of trivialisations
of the restricted line are required as input. -/
theorem point_twist_iso (L : X.Modules) {ι : Type} (O : ι → X.Opens) (ho : iSup O = ⊤)
    (B : ∀ j, L.over (O j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O j)))
    (C : SurfacePointCut q) :
    Nonempty (homSheaf X L (pointSheaf C) ≅ pointSheaf C) := by
  classical
  let _ := isolated_point_topology C
  let : IsClosedImmersion C.i := C.closed
  choose j hj using fun x : X => Opens.mem_iSup.mp (ho.ge (Opens.mem_top x))
  let V (x : X) : X.Opens := ⟨(C.i '' {z | C.i z ≠ x})ᶜ,
    (C.i.isClosedMap _ (isClosed_discrete _)).isOpen_compl⟩
  let W (x : X) := O (j x) ⊓ V x
  have hw : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    refine Opens.mem_iSup.mpr ⟨x, hj x, ?_⟩
    rintro ⟨z, hz, he⟩
    exact hz he
  have he (x : X) (z : C.terminal) (hz : C.i z ∈ W x) : C.i z = x := by
    by_contra hn
    exact hz.2 ⟨z, hn, rfl⟩
  let E (x : X) := overHomFrameIso X L (pointSheaf C)
    (actualOpenFrame_restrict (show W x ≤ O (j x) from inf_le_left) (B (j x)))
  let D := homSheaf X L (pointSheaf C)
  suffices ∀ x y, restrict X D (pointSheaf C) (inf_le_left : W x ⊓ W y ≤ W x) (E x).hom =
      restrict X D (pointSheaf C) inf_le_right (E y).hom by
    obtain ⟨e, _⟩ := exists_globalIso X D (pointSheaf C) W hw E this
    exact ⟨e⟩
  intro x y
  by_cases hxy : x = y
  · subst y
    rfl
  let _ := hom_off_points C D (W x ⊓ W y)
    (fun z hz => hxy ((he x z hz.1).symm.trans (he y z hz.2)))
  exact Subsingleton.elim _ _

/-- Any short exact sequence ending in a geometric point quotient keeps
that very quotient after twisting the first two terms by the dual line. -/
theorem RestrictionSequence.twistPoint {A D : X.Modules} {C : SurfacePointCut q}
    (s : RestrictionSequence A D (pointSheaf C)) (L : X.Modules)
    {ι : Type} (O : ι → X.Opens) (ho : iSup O = ⊤)
    (B : ∀ j, L.over (O j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O j))) :
    RestrictionSequence (homSheaf X L A) (homSheaf X L D) (pointSheaf C) := by
  obtain ⟨e⟩ := point_twist_iso L O ho B C
  obtain ⟨f, g, w, h⟩ := s.twist L O ho B
  let S := ShortComplex.mk f g w
  let T := ShortComplex.mk f (g ≫ e.hom) (by rw [← Category.assoc, w, zero_comp])
  let E : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    (by simp [S, T]) (by simp [S, T])
  exact ⟨T.f, T.g, T.zero, ShortComplex.shortExact_of_iso E h⟩

end WP.NefFoundations.NativeCuts
