import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleAllFibreDescent
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedGeometricStabilityDescent
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedProjectionDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-! The actual smooth marked neighbourhood descends through a closed fpqc cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MorphismProperty
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The smooth neighbourhood of a literal Cartesian mark descends along an
actual surjective flat, quasi-compact, universally closed map. -/
def smoothSectionNeighbourhood_descends_closedFpqc {S T X : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (u : T ⟶ S) [Surjective u] [Flat u] [QuasiCompact u] [UniversallyClosed u]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S) (i : Fin n)
    (h : SmoothSectionNeighbourhood (pullback.snd p u) (cartesianMarks p u s hs i)) :
    SmoothSectionNeighbourhood p (s i) := by
  let Y := pullback p u
  let g : Y ⟶ X := pullback.fst p u
  let q : Y ⟶ T := pullback.snd p u
  have H : IsPullback g q p u := IsPullback.of_hasPullback p u
  let : UniversallyClosed g := MorphismProperty.of_isPullback H.flip inferInstance
  let : IsOpenImmersion h.j := h.open_j
  have hClosed : IsClosed (g '' (Set.range h.j)ᶜ) :=
    g.isClosedMap _ h.j.isOpenEmbedding.isOpen_range.isClosed_compl
  let V : X.Opens := ⟨(g '' (Set.range h.j)ᶜ)ᶜ, hClosed.isOpen_compl⟩
  have hMark : Set.range (s i) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩ ⟨y, hy, hgy⟩
    obtain ⟨t, ht, _⟩ := Scheme.exists_preimage_of_isPullback
      (cartesianMarkedSection_isPullback p u s hs i) y x hgy
    apply hy
    refine ⟨h.sectionLift t, ?_⟩
    rw [← Scheme.Hom.comp_apply, h.factor, ht]
  let W := g ⁻¹ᵁ V
  have hW : Set.range W.ι ⊆ Set.range h.j := by
    rw [Scheme.Opens.range_ι]
    intro y hy
    by_contra hBad
    exact hy ⟨y, hBad, rfl⟩
  let t := IsOpenImmersion.lift h.j W.ι hW
  have ht : t ≫ h.j = W.ι := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion t := inferInstance
  let : Smooth (h.j ≫ q) := h.smooth
  have hpW : Smooth (W.ι ≫ q) := by
    rw [← ht, Category.assoc]
    infer_instance
  have H' := (isPullback_morphismRestrict g V).paste_vert H
  let Q : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hu : Q u := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact {
    U := V
    j := V.ι
    open_j := inferInstance
    sectionLift := IsOpenImmersion.lift V.ι (s i) hMark
    factor := IsOpenImmersion.lift_fac _ _ _
    smooth := MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) H'.flip hu hpW }

/-- The original projection and ordered sections carry the full prestable
family data if their actual pullback along a closed étale cover does. -/
def pointedPrestableFamilyOfClosedEtalePullback {S T X : Scheme.{0}} {genus n : ℕ}
    (p : X ⟶ S) (u : T ⟶ S) [Surjective u] [Etale u] [QuasiCompact u] [UniversallyClosed u]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    [IsProper (pullback.snd p u)] [Flat (pullback.snd p u)]
    [LocallyOfFinitePresentation (pullback.snd p u)]
    [GeometricallyConnected (pullback.snd p u)] [GeometricallyReduced (pullback.snd p u)]
    (hFibres : ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ T),
      PrestableFieldFibre (pullback.snd (pullback.snd p u) y) genus)
    (hDisjoint : Pairwise (fun i j => Disjoint (Set.range (cartesianMarks p u s hs i))
      (Set.range (cartesianMarks p u s hs j))))
    (hSmooth : ∀ i, SmoothSectionNeighbourhood (pullback.snd p u) (cartesianMarks p u s hs i)) :
    PointedPrestableFamily S genus n := by
  let hProjection := prestableProjectionProperties_descend_fppf p u
  let : IsProper p := hProjection.1
  exact {
    curve := X
    projection := p
    proper := hProjection.1
    flat := hProjection.2.1
    lfp := hProjection.2.2.1
    connected := hProjection.2.2.2.1
    reduced := hProjection.2.2.2.2
    geometricFibres := allPrestableFieldFibres_descend_etale p u hFibres
    marks := s
    section_eq := hs
    disjoint := cartesianMarks_disjoint_descends p u s hs hDisjoint
    smoothMarks := fun i => smoothSectionNeighbourhood_descends_closedFpqc p u s hs i (hSmooth i) }

/-- Stability descends on the original ordered scheme when the supplied
stable family lies on its literal closed étale pullback. -/
def stableMarkedCurveFamilyOfClosedEtalePullback {S T X : Scheme.{0}} {genus n : ℕ}
    (p : X ⟶ S) (u : T ⟶ S) [Surjective u] [Etale u] [QuasiCompact u] [UniversallyClosed u]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    (G : StableMarkedCurveFamily T genus n)
    (hCurve : G.prestable.curve = pullback p u)
    (hProjection : eqToHom hCurve.symm ≫ G.prestable.projection = pullback.snd p u)
    (hMarks : ∀ i, G.prestable.marks i ≫ eqToHom hCurve = cartesianMarks p u s hs i) :
    StableMarkedCurveFamily S genus n := by
  rcases G with ⟨⟨Y, q, hProper, hFlat, hFp, hConn, hRed, hFibres, m, hSection,
    hDisjoint, hSmooth⟩, hStable⟩
  dsimp only at hCurve hProjection hMarks
  subst Y
  simp only [eqToHom_refl, Category.id_comp] at hProjection
  subst q
  simp only [eqToHom_refl, Category.comp_id] at hMarks
  have hm := funext hMarks
  subst m
  let := hProper
  let := hFlat
  let := hFp
  let := hConn
  let := hRed
  let F := pointedPrestableFamilyOfClosedEtalePullback p u s hs hFibres hDisjoint hSmooth
  refine ⟨F, geometricAutomorphisms_finite_descends F u ?_⟩
  exact hStable

private def transportPointedPrestableFamily {S Y : Scheme.{0}} {genus n : ℕ}
    (F : PointedPrestableFamily S genus n) (q : Y ⟶ S) (t : Fin n → (S ⟶ Y))
    (a : MarkedFamilyIso F.projection q F.marks t) : PointedPrestableFamily S genus n := by
  have transfer (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
      (h : P F.projection) : P q :=
    (MorphismProperty.cancel_left_of_respectsIso P a.iso.hom q).mp (a.hom_over.symm ▸ h)
  have ht (i : Fin n) : t i ≫ q = 𝟙 S := by
    rw [← a.marks i, Category.assoc, a.hom_over, F.section_eq]
  refine {
    curve := Y
    projection := q
    proper := transfer @IsProper F.proper
    flat := transfer @Flat F.flat
    lfp := transfer @LocallyOfFinitePresentation F.lfp
    connected := transfer @GeometricallyConnected F.connected
    reduced := transfer @GeometricallyReduced F.reduced
    geometricFibres := ?_
    marks := t
    section_eq := ht
    disjoint := ?_
    smoothMarks := ?_ }
  · intro K _ y
    let b := a.cartesian y F.section_eq ht
    exact prestableFieldFibre_of_iso (F.geometricFibres K y) b.symm.iso b.symm.hom_over
  · intro i j hij
    rw [← a.marks i, ← a.marks j]
    change Disjoint (Set.range (a.iso.hom ∘ F.marks i)) (Set.range (a.iso.hom ∘ F.marks j))
    rw [Set.range_comp, Set.range_comp]
    exact Set.disjoint_image_of_injective a.iso.hom.homeomorph.injective (F.disjoint hij)
  · intro i
    let N := F.smoothMarks i
    let : IsOpenImmersion N.j := N.open_j
    refine {
      U := N.U
      j := N.j ≫ a.iso.hom
      open_j := inferInstance
      sectionLift := N.sectionLift
      factor := ?_
      smooth := ?_ }
    · rw [← Category.assoc, N.factor, a.marks]
    · rw [Category.assoc, a.hom_over]
      exact N.smooth

private def transportStableMarkedCurveFamily {S Y : Scheme.{0}} {genus n : ℕ}
    (G : StableMarkedCurveFamily S genus n) (q : Y ⟶ S) (t : Fin n → (S ⟶ Y))
    (a : MarkedFamilyIso G.prestable.projection q G.prestable.marks t) :
    StableMarkedCurveFamily S genus n := by
  let F := transportPointedPrestableFamily G.prestable q t a
  refine ⟨F, ?_⟩
  intro K _ _ y
  let b := a.cartesian y G.prestable.section_eq F.section_eq
  let pG := G.prestable.projection
  let mG := cartesianMarks pG y G.prestable.marks G.prestable.section_eq
  let : Finite (MarkedFamilyIso (pullback.snd pG y) (pullback.snd pG y) mG mG) :=
    G.stable K y
  exact Finite.of_injective b.automorphismEquiv.symm b.automorphismEquiv.symm.injective

/-- The original projection with its ordered sections is stable when its
literal closed étale pullback is isomorphic to the supplied stable family. -/
def stableMarkedCurveFamilyDescendsClosedEtale {S T X : Scheme.{0}} {genus n : ℕ}
    (p : X ⟶ S) (u : T ⟶ S) [Surjective u] [Etale u] [QuasiCompact u] [UniversallyClosed u]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    (G : StableMarkedCurveFamily T genus n)
    (a : MarkedFamilyIso G.prestable.projection (pullback.snd p u) G.prestable.marks
      (cartesianMarks p u s hs)) : StableMarkedCurveFamily S genus n := by
  let H := transportStableMarkedCurveFamily G (pullback.snd p u) (cartesianMarks p u s hs) a
  apply stableMarkedCurveFamilyOfClosedEtalePullback p u s hs H rfl
  · simp only [eqToHom_refl, Category.id_comp]
    rfl
  · intro i
    simp only [eqToHom_refl, Category.comp_id]
    rfl

/-- Transfer the actual stable family along its supplied marked
isomorphism over the same base, retaining the target scheme and sections. -/
def stableMarkedCurveFamilyOfMarkedIso {S Y : Scheme.{0}} {genus n : ℕ}
    (G : StableMarkedCurveFamily S genus n) (q : Y ⟶ S) (t : Fin n → (S ⟶ Y))
    (a : MarkedFamilyIso G.prestable.projection q G.prestable.marks t) :
    StableMarkedCurveFamily S genus n :=
  transportStableMarkedCurveFamily G q t a

end WP.AlgebraicGeometry.MarkedCurves
