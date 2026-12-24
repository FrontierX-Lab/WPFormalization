import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverLocalProperties
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Reconstruction of an actual stable marked family from open Cartesian
charts of its total scheme and actual ordered sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X : Scheme.{0}} {g n : ℕ}

/-- The given local marked families on the actual inverse images of a
base open cover, including the identifications of all labelled marks. -/
structure StableMarkedOpenCharts (𝒰 : S.OpenCover) (p : X ⟶ S) (s : Fin n → (S ⟶ X)) where
  family : ∀ i, StableMarkedCurveFamily (𝒰.X i) g n
  map : ∀ i, (family i).prestable.curve ⟶ X
  cartesian : ∀ i, IsPullback (map i) (family i).prestable.projection p (𝒰.f i)
  marks : ∀ i k, (family i).prestable.marks k ≫ map i = 𝒰.f i ≫ s k

namespace StableMarkedOpenCharts

variable {𝒰 : S.OpenCover} {p : X ⟶ S} {s : Fin n → (S ⟶ X)}
  (c : StableMarkedOpenCharts (g := g) 𝒰 p s)

/-- The given marked chart is isomorphic to the literal marked pullback. -/
def markedIso (hs : ∀ k, s k ≫ p = 𝟙 S) (i : 𝒰.I₀) :
    MarkedFamilyIso (c.family i).prestable.projection (pullback.snd p (𝒰.f i))
      (c.family i).prestable.marks (cartesianMarks p (𝒰.f i) s hs) where
  iso := (c.cartesian i).isoPullback
  hom_over := (c.cartesian i).isoPullback_hom_snd
  marks k := by
    apply pullback.hom_ext
    · rw [Category.assoc, (c.cartesian i).isoPullback_hom_fst, cartesianMarks_fst]
      exact c.marks i k
    · rw [Category.assoc, (c.cartesian i).isoPullback_hom_snd, cartesianMarks_snd]
      exact (c.family i).prestable.section_eq k

/-- The marked field fibres in a chart and in the reconstructed family are
the same marked Cartesian fibre over the original field. -/
def fieldIso (hs : ∀ k, s k ≫ p = 𝟙 S) (i : 𝒰.I₀) {K : Type} [Field K]
    (v : Spec (CommRingCat.of K) ⟶ 𝒰.X i) :
    MarkedFamilyIso (pullback.snd (c.family i).prestable.projection v)
      (pullback.snd p (v ≫ 𝒰.f i)) (fibreMarks (c.family i).prestable v)
      (cartesianMarks p (v ≫ 𝒰.f i) s hs) :=
  ((c.markedIso hs i).cartesian v (c.family i).prestable.section_eq
    (cartesianMarks_snd p (𝒰.f i) s hs)).trans (iteratedCartesianMarkedIso p (𝒰.f i) v s hs)

include c in
private theorem disjoint_marks (hs : ∀ k, s k ≫ p = 𝟙 S) :
    Pairwise (fun k l => Disjoint (Set.range (s k)) (Set.range (s l))) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  rintro z ⟨x,rfl⟩ ⟨y,hy⟩
  have hsection (i : Fin n) (x : S) : p (s i x) = x := by
    have h := congrArg (fun f : S ⟶ S => f x) (hs i)
    change p (s i x) = x at h
    exact h
  have hxy : y = x := by
    rw [← hsection l y, hy, hsection]
  subst y
  obtain ⟨i,w,rfl⟩ := 𝒰.exists_eq x
  have hMark (k : Fin n) : c.map i ((c.family i).prestable.marks k w) = s k (𝒰.f i w) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun f : 𝒰.X i ⟶ X => f w) (c.marks i k)
  let : IsOpenImmersion (c.map i) :=
    MorphismProperty.of_isPullback (c.cartesian i).flip (inferInstance : IsOpenImmersion (𝒰.f i))
  have hEqual := (c.map i).isOpenEmbedding.injective ((hMark l).trans (hy.trans (hMark k).symm))
  exact Set.disjoint_left.mp ((c.family i).prestable.disjoint hkl) ⟨w,rfl⟩ ⟨w,hEqual⟩

private def smooth_marks [LocallyOfFinitePresentation p] (k : Fin n) :
    SmoothSectionNeighbourhood p (s k) := by
  let N (i : 𝒰.I₀) := (c.family i).prestable.smoothMarks k
  let v (i : 𝒰.I₀) := (N i).j ≫ c.map i
  letI (i : 𝒰.I₀) : IsOpenImmersion ((N i).j) := (N i).open_j
  letI (i : 𝒰.I₀) : IsOpenImmersion (c.map i) :=
    MorphismProperty.of_isPullback (c.cartesian i).flip (inferInstance : IsOpenImmersion (𝒰.f i))
  letI (i : 𝒰.I₀) : IsOpenImmersion (v i) :=
    inferInstanceAs (IsOpenImmersion ((N i).j ≫ c.map i))
  refine smoothSectionNeighbourhood_of_openCover p (s k) 𝒰 (fun i => (N i).U) v
    (fun i => (N i).sectionLift) (fun i => ?_) (fun i => ?_)
  · rw [show v i = (N i).j ≫ c.map i from rfl, ← Category.assoc, (N i).factor, c.marks]
  · let : Smooth ((N i).j ≫ (c.family i).prestable.projection) := (N i).smooth
    change Smooth (((N i).j ≫ c.map i) ≫ p)
    rw [Category.assoc, (c.cartesian i).w, ← Category.assoc]
    infer_instance

/-- The genuine prestable family on the given total scheme, with all
invariants determined by its original marked open charts. -/
def assemblePrestable (hs : ∀ k, s k ≫ p = 𝟙 S) : PointedPrestableFamily S g n := by
  letI : LocallyOfFinitePresentation p := localProperty_of_cartesian_openCover
    𝒰 p _ c.map c.cartesian (fun i => (c.family i).prestable.lfp)
  exact {
    curve := X
    projection := p
    proper := localProperty_of_cartesian_openCover
      𝒰 p _ c.map c.cartesian (fun i => (c.family i).prestable.proper)
    flat := localProperty_of_cartesian_openCover
      𝒰 p _ c.map c.cartesian (fun i => (c.family i).prestable.flat)
    lfp := inferInstance
    connected := by
      rw [GeometricallyConnected.eq_geometrically]
      exact localProperty_of_cartesian_openCover 𝒰 p _ c.map c.cartesian
        (fun i => (c.family i).prestable.connected.geometrically_connectedSpace)
    reduced := by
      rw [GeometricallyReduced.eq_geometrically]
      exact localProperty_of_cartesian_openCover 𝒰 p _ c.map c.cartesian
        (fun i => (c.family i).prestable.reduced.geometrically_isReduced)
    geometricFibres := fun K _ y => by
      let h := fieldMap_factors_openCover 𝒰 K y
      let i := h.choose
      let v := h.choose_spec.choose
      have hv : v ≫ 𝒰.f i = y := h.choose_spec.choose_spec
      let e := c.fieldIso hs i v
      have hIso := prestableFieldFibre_of_iso ((c.family i).prestable.geometricFibres K v)
        e.symm.iso e.symm.hom_over
      rwa [hv] at hIso
    marks := s
    section_eq := hs
    disjoint := c.disjoint_marks hs
    smoothMarks := c.smooth_marks }

/-- The actual glued family is stable because every geometric field
fibre identifies its marked automorphisms with those of one original chart. -/
def assembleStable (hs : ∀ k, s k ≫ p = 𝟙 S) : StableMarkedCurveFamily S g n where
  prestable := c.assemblePrestable hs
  stable K _ _ y := by
    obtain ⟨i,v,hv⟩ := fieldMap_factors_openCover 𝒰 K y
    subst y
    let e := c.fieldIso hs i v
    have := (c.family i).stable K v
    exact Finite.of_injective e.automorphismEquiv.symm e.automorphismEquiv.symm.injective

end StableMarkedOpenCharts

end WP.AlgebraicGeometry.MarkedCurves
