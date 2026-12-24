import Papers.WP.Proof.AlgebraicGeometry.ActualValuedMarkedEtaleCoordinate

/-! Separating two marked sections that meet in the smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

variable {p : S ⟶ Spec (CommRingCat.of R)} {s t : Spec (CommRingCat.of R) ⟶ S}

/-- The inverse image of zero is the specified section, scheme-theoretically. -/
structure EtaleAxis (p : S ⟶ B) (s : B ⟶ S) where
  src : Scheme.{0}
  inc : src ⟶ S
  coord : src ⟶ A
  lift : B ⟶ src
  open_inc : IsOpenImmersion inc
  etale_coord : Etale coord
  base : coord ≫ axis R = inc ≫ p
  fac : lift ≫ inc = s
  cart : IsPullback lift (𝟙 _) coord (value (0 : R))

attribute [instance] EtaleAxis.open_inc EtaleAxis.etale_coord

namespace EtaleAxis

theorem recenter (i : T ⟶ S) [IsOpenImmersion i] (c : T ⟶ A) [Etale c]
    (h : c ≫ axis R = i ≫ p) {w : B ⟶ T} (hw : w ≫ i = s) {r : R}
    (hr : w ≫ c = value r) : Nonempty (EtaleAxis p s) := by
  let m := c ≫ (translate (-r)).hom
  have hm : w ≫ m = value (0 : R) := by
    rw [show m = _ from rfl, ← Category.assoc,hr,translate_value,add_neg_cancel]
  have : IsClosedImmersion (value (0 : R) ≫ axis R) := by rw [value_base]; infer_instance
  let : IsClosedImmersion (value (0 : R)) := IsClosedImmersion.of_comp _ (axis R)
  obtain ⟨U,u,hu,hc⟩ := actualEtaleMarkedSquare_openCartesian m w _ hm
  refine ⟨⟨_,U.ι ≫ i,U.ι ≫ m,u,inferInstance,inferInstance,?_,?_,hc⟩⟩
  · rw [Category.assoc,show m = _ from rfl,Category.assoc,translate_base,h,Category.assoc]
  rw [← Category.assoc,hu,hw]

theorem marked [IsLocalRing R] {g n : ℕ} (F : StableMarkedCurveFamily B g n) (i : Fin n) :
    Nonempty (EtaleAxis F.prestable.projection (F.prestable.marks i)) := by
  obtain ⟨W,j,c,v,hj,hc,hg,hv⟩ := etale_marked_chart F i
  obtain ⟨r,hr⟩ := value_of_section (v ≫ c) (by
    rw [Category.assoc,hg,← Category.assoc,hv,F.prestable.section_eq])
  exact recenter j c hg hv hr

variable (F : EtaleAxis p s)

theorem zero : F.lift ≫ F.coord = value (0 : R) := F.cart.w.trans (Category.id_comp _)

theorem unique_zero {w : B ⟶ F.src} (hw : w ≫ F.coord = value (0 : R)) :
    w = F.lift := by
  obtain ⟨l,hl,hl'⟩ := F.cart.exists_lift w (𝟙 _) (hw.trans (Category.id_comp _).symm)
  rw [Category.comp_id] at hl'
  rw [← hl, hl',Category.id_comp]

include F in
theorem section_eq : s ≫ p = 𝟙 _ := by
  rw [← F.fac, Category.assoc, ← F.base, ← Category.assoc, F.zero, value_base]

theorem collision [IsLocalRing R] (ht : t ≫ p = 𝟙 _)
    (he : t (IsLocalRing.closedPoint R) = s (IsLocalRing.closedPoint R)) :
    ∃ (u : B ⟶ F.src) (x : R), u ≫ F.inc = t ∧ u ≫ F.coord = value x := by
  obtain ⟨u, hu⟩ := lift_local F.inc t (by
    rw [he]
    exact ⟨_, congrArg (fun f => f (IsLocalRing.closedPoint R)) F.fac⟩)
  obtain ⟨x, hx⟩ := value_of_section (u ≫ F.coord) (by
    rw [Category.assoc, F.base, ← Category.assoc, hu, ht])
  exact ⟨u, x, hu, hx⟩

variable [IsSeparated p]

def away (F : EtaleAxis p s) : S.Opens :=
  let _ : IsClosedImmersion (s ≫ p) := by rw [F.section_eq]; infer_instance
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp _ p
  ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem cover (x : S) : x ∈ Set.range F.inc ∨ x ∈ Set.range F.away.ι := by
  rw [Scheme.Opens.range_ι]
  by_cases hx : x ∈ Set.range s
  · obtain ⟨y, rfl⟩ := hx
    exact Or.inl ⟨_, congrArg (fun f => f y) F.fac⟩
  exact Or.inr hx

theorem away_eq :
    F.inc ⁻¹ᵁ F.away.ι.opensRange = F.coord ⁻¹ᵁ PrimeSpectrum.basicOpen (X : R[X]) := by
  ext x
  change F.inc x ∈ Set.range F.away.ι ↔ X ∉ (F.coord x).asIdeal
  rw [Scheme.Opens.range_ι, value_zero_iff]
  change F.inc x ∉ Set.range s ↔ _
  rw [← congrArg (fun f : B ⟶ S => Set.range f) F.fac, ← F.zero]
  apply not_congr
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, congrArg F.coord (F.inc.isOpenEmbedding.injective hz)⟩
  rintro ⟨z, hz⟩
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback F.cart x z (by
    rw [F.zero] at hz
    exact hz.symm)
  exact ⟨w,congrArg F.inc hw⟩

end EtaleAxis

end WP.AlgebraicGeometry.MarkedCurves.SepTree
