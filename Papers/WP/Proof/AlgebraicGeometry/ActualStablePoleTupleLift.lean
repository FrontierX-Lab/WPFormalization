import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageDisjointSections
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothFromFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFibreCohomologyFieldChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularLocusFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Irreducible

/-! A closed-fibre point gives a tautological section over a faithfully flat local base. -/

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves

section ClosedFibreStalkSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of R)) (x : X)

/-- The actual base map from the local ring at the chosen point of the total scheme. -/
abbrev actualClosedFibreStalkBase : Spec (X.presheaf.stalk x) ⟶ Spec (CommRingCat.of R) :=
  X.fromSpecStalk x ≫ q

/-- The diagonal section on the family pulled back to the chosen local ring. -/
def actualClosedFibreStalkSection :
    Spec (X.presheaf.stalk x) ⟶ pullback q (actualClosedFibreStalkBase q x) :=
  pullback.lift (X.fromSpecStalk x) (𝟙 _) (Category.id_comp _).symm

@[reassoc]
theorem actualClosedFibreStalkSection_fst :
    actualClosedFibreStalkSection q x ≫ pullback.fst q (actualClosedFibreStalkBase q x) =
      X.fromSpecStalk x :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem actualClosedFibreStalkSection_snd :
    actualClosedFibreStalkSection q x ≫ pullback.snd q (actualClosedFibreStalkBase q x) = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- Every original field-valued point is recovered on this actual section by
the canonical morphism from its field to the stalk spectrum. -/
theorem actualClosedFibreStalkSection_originalPoint {K : Type} [Field K]
    (a : Spec (CommRingCat.of K) ⟶ X) :
    Spec.map (Scheme.stalkClosedPointTo a) ≫
      actualClosedFibreStalkSection q (a (closedPoint K)) ≫
        pullback.fst q (actualClosedFibreStalkBase q (a (closedPoint K))) = a := by
  rw [actualClosedFibreStalkSection_fst, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

/-- At a point of the closed fibre the actual local coefficient change is faithfully flat. -/
theorem actualClosedFibreStalkBase_faithfullyFlat [IsLocalRing R] [Flat q]
    (hx : q x = closedPoint R) :
    (Spec.preimage (actualClosedFibreStalkBase q x)).hom.FaithfullyFlat := by
  let f := Spec.preimage (actualClosedFibreStalkBase q x)
  have hf : Spec.map f = actualClosedFibreStalkBase q x := Spec.map_preimage _
  have hflat : f.hom.Flat := by
    apply Flat.SpecMap_iff.mp
    rw [hf, actualClosedFibreStalkBase, ← Scheme.SpecMap_stalkMap_fromSpecStalk q]
    let : Flat (Spec.map (q.stalkMap x)) := Flat.SpecMap_iff.mpr (Flat.stalkMap q x)
    have hi (b : Spec (CommRingCat.of R)) (h : b = closedPoint R) :
        IsIso ((Spec (CommRingCat.of R)).fromSpecStalk b) := by
      subst b
      rw [← Spec_stalkClosedPointIso]
      infer_instance
    let : IsIso ((Spec (CommRingCat.of R)).fromSpecStalk (q x)) := hi (q x) hx
    infer_instance
  have hl : IsLocalHom f.hom := by
    apply (isLocalHom_iff_comap_closedPoint f.hom).mpr
    change Spec.map f (closedPoint (X.presheaf.stalk x)) = closedPoint R
    rw [hf, actualClosedFibreStalkBase, Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint, hx]
  exact @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ f.hom.toAlgebra _ _ hflat hl

/-- Noetherianity of the actual local coefficient ring follows from finite type. -/
theorem actualClosedFibreStalkBase_noetherian [IsNoetherianRing R] [LocallyOfFiniteType q] :
    IsNoetherianRing (X.presheaf.stalk x) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  infer_instance

end ClosedFibreStalkSection

section SimultaneousClosedFibreSections

/-! Simultaneous sections through prescribed geometric points on the closed fibre. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

private theorem exists_pointedFinitePower {S X T : Scheme.{0}} (q : X ⟶ S)
    [Flat q] [LocallyOfFiniteType q] (b : T ⟶ S) {n : ℕ}
    (a : Fin n → (T ⟶ X)) (ha : ∀ i, a i ≫ q = b) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ S) (v : T ⟶ Y) (e : Fin n → (Y ⟶ X)),
      Flat p ∧ LocallyOfFiniteType p ∧ v ≫ p = b ∧ ∀ i, e i ≫ q = p ∧ v ≫ e i = a i := by
  induction n with
  | zero =>
    exact ⟨S, 𝟙 _, b, Fin.elim0, inferInstance, inferInstance, Category.comp_id b,
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Y, p, v, e, hp, hft, hv, he⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
    let : Flat p := hp
    let : LocallyOfFiniteType p := hft
    let t := pullback.lift (a 0) v ((ha 0).trans hv.symm)
    let r := pullback.snd q p
    let E : Fin (n + 1) → (pullback q p ⟶ X) :=
      Fin.cons (pullback.fst q p) (fun i => r ≫ e i)
    refine ⟨pullback q p, r ≫ p, t, E, inferInstance, inferInstance, ?_, ?_⟩
    · rw [← Category.assoc, show t ≫ r = v from pullback.lift_snd _ _ _, hv]
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨pullback.condition, pullback.lift_fst _ _ _⟩
      | succ j =>
        change (r ≫ e j) ≫ q = r ≫ p ∧ t ≫ r ≫ e j = a j.succ
        rw [Category.assoc, (he j).1, ← Category.assoc t, show t ≫ r = v from
          pullback.lift_snd _ _ _, (he j).2]
        exact ⟨rfl, rfl⟩

variable {R K : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Field K]
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R)) [Flat q] [LocallyOfFiniteType q]
  (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

set_option maxHeartbeats 750000 in
-- The same stalk map into K recovers each original field-valued point as an arrow.
/-- Take the stalk at the indicated tuple in the relative finite power of the family.
It is one faithfully flat Noetherian local algebra, carrying all prescribed sections
with their original simultaneous geometric specialization. -/
theorem exists_actualSimultaneousClosedFibreSections (hb : b (closedPoint K) = closedPoint R)
    {n : ℕ} (a : Fin n → (Spec (CommRingCat.of K) ⟶ X)) (ha : ∀ i, a i ≫ q = b) :
    ∃ (A : CommRingCat.{0}) (_ : IsLocalRing A) (t : Spec A ⟶ Spec (CommRingCat.of R))
      (w : A ⟶ CommRingCat.of K) (s : Fin n → (Spec A ⟶ pullback q t)),
      IsNoetherianRing A ∧ (Spec.preimage t).hom.FaithfullyFlat ∧ IsLocalHom w.hom ∧
      Spec.map w ≫ t = b ∧
      ∀ i, s i ≫ pullback.snd q t = 𝟙 _ ∧ Spec.map w ≫ s i ≫ pullback.fst q t = a i := by
  obtain ⟨Y, p, v, e, hp, hft, hv, he⟩ := exists_pointedFinitePower q b a ha
  let : Flat p := hp
  let : LocallyOfFiniteType p := hft
  let y := v (closedPoint K)
  let A := Y.presheaf.stalk y
  let j := Y.fromSpecStalk y
  let t := actualClosedFibreStalkBase p y
  let w := Scheme.stalkClosedPointTo v
  have hw : Spec.map w ≫ j = v := Scheme.Spec_stalkClosedPointTo_fromSpecStalk v
  have hy : p y = closedPoint R := by
    change (v ≫ p) (closedPoint K) = _
    rw [hv, hb]
  have h (i : Fin n) : (j ≫ e i) ≫ q = 𝟙 _ ≫ t := by
    rw [Category.assoc, (he i).1, Category.id_comp]
  let s (i : Fin n) := pullback.lift (j ≫ e i) (𝟙 _) (h i)
  refine ⟨A, inferInstance, t, w, s, actualClosedFibreStalkBase_noetherian p y,
    actualClosedFibreStalkBase_faithfullyFlat p y hy, inferInstance, ?_, fun i =>
      ⟨pullback.lift_snd _ _ _, ?_⟩⟩
  · change Spec.map w ≫ j ≫ p = b
    rw [← Category.assoc, hw, hv]
  · rw [show s i ≫ pullback.fst q t = j ≫ e i from pullback.lift_fst _ _ _,
      ← Category.assoc, hw, (he i).2]

end SimultaneousClosedFibreSections

section SimultaneousClosedFibreDisjoint

/-! Disjoint sections on the faithfully flat local scheme of the prescribed tuple. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {A : CommRingCat.{0}} [IsLocalRing A] {K : Type} [Field K]
  (w : A ⟶ CommRingCat.of K) [IsLocalHom w.hom]

private theorem disjoint_of_separated_closedValues {Z : Scheme.{0}} (p : Z ⟶ Spec A)
    [IsSeparated p] (a d : Spec A ⟶ Z) (ha : a ≫ p = 𝟙 _) (hd : d ≫ p = 𝟙 _)
    (h : actualScalarSection (Spec.map w) p a ha (closedPoint K) ≠
      actualScalarSection (Spec.map w) p d hd (closedPoint K)) :
    Disjoint (Set.range a) (Set.range d) := by
  have : IsClosedImmersion (d ≫ p) := by rw [hd]; infer_instance
  let : IsClosedImmersion d := IsClosedImmersion.of_comp _ p
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hx
  have hc : IsClosed (a ⁻¹' Set.range d) :=
    d.isClosedEmbedding.isClosed_range.preimage a.continuous
  have h0 : a (closedPoint A) ∈ Set.range d :=
    (IsLocalRing.specializes_closedPoint x).mem_closed hc hx
  obtain ⟨y, hy⟩ := h0
  have he : y = closedPoint A := by
    have h' := congrArg (fun z => p z) hy
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hd, ha] at h'
    exact h'
  apply h
  apply (actualScalarSection_apply_eq_iff (Spec.map w) p a d ha hd (closedPoint K)).mpr
  rw [Spec_closedPoint, ← he]
  subst y
  exact hy.symm

variable {X S : Scheme.{0}} (q : X ⟶ S) (t : Spec A ⟶ S) (b : Spec (CommRingCat.of K) ⟶ S)
  (hb : Spec.map w ≫ t = b)

private def tupleToFibre :
    pullback (Spec.map w) (pullback.snd q t) ⟶ pullback q b :=
  pullback.lift (pullback.snd _ _ ≫ pullback.fst q t) (pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← pullback.condition,
      Category.assoc, hb])

omit [IsLocalRing A] [IsLocalHom w.hom] in
private theorem tupleToFibre_recovers (s : Spec A ⟶ pullback q t)
    (hs : s ≫ pullback.snd q t = 𝟙 _) (a : Spec (CommRingCat.of K) ⟶ pullback q b)
    (ha : a ≫ pullback.snd q b = 𝟙 _)
    (h : Spec.map w ≫ s ≫ pullback.fst q t = a ≫ pullback.fst q b) :
    actualScalarSection (Spec.map w) (pullback.snd q t) s hs ≫ tupleToFibre w q t b hb = a := by
  apply pullback.hom_ext
  · rw [Category.assoc, tupleToFibre, pullback.lift_fst,
      actualScalarSection_snd_assoc, h]
  · rw [Category.assoc, tupleToFibre, pullback.lift_snd, actualScalarSection_fst, ha]

include hb in
/-- The comparison is in the original geometric fibre, so conjugate points with
the same underlying image on the initial scheme remain distinct. -/
theorem actualSimultaneousClosedFibreSections_disjoint [IsSeparated q]
    (s s' : Spec A ⟶ pullback q t)
    (hs : s ≫ pullback.snd q t = 𝟙 _) (hs' : s' ≫ pullback.snd q t = 𝟙 _)
    (a a' : Spec (CommRingCat.of K) ⟶ pullback q b)
    (ha : a ≫ pullback.snd q b = 𝟙 _) (ha' : a' ≫ pullback.snd q b = 𝟙 _)
    (h : Spec.map w ≫ s ≫ pullback.fst q t = a ≫ pullback.fst q b)
    (h' : Spec.map w ≫ s' ≫ pullback.fst q t = a' ≫ pullback.fst q b)
    (hne : a (closedPoint K) ≠ a' (closedPoint K)) :
    Disjoint (Set.range s) (Set.range s') := by
  apply disjoint_of_separated_closedValues w (pullback.snd q t) s s' hs hs'
  intro he
  have hu := congrArg (fun z => tupleToFibre w q t b hb z) he
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    tupleToFibre_recovers w q t b hb s hs a ha h,
    tupleToFibre_recovers w q t b hb s' hs' a' ha' h'] at hu
  exact hne hu

end SimultaneousClosedFibreDisjoint

section SimultaneousPrestableSmoothMarks

/-! Auxiliary points and the original ordered marks after one local coefficient change. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open WP.Geometry WP.Geometry.Prestable

private def smooth_section_of_original_value
    {A : CommRingCat.{0}} [IsLocalRing A] {X S : Scheme.{0}} (q : X ⟶ S)
    [LocallyOfFinitePresentation q] (t : Spec A ⟶ S) (s : Spec A ⟶ pullback q t)
    (hs : pullback.fst q t (s (closedPoint A)) ∈ q.smoothLocus) :
    SmoothSectionNeighbourhood (pullback.snd q t) s := by
  let W := q.smoothLocus
  let i := pullback.fst q t
  let v := pullback.fst i W.ι
  let : Smooth (W.ι ≫ q) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext z
    exact ⟨fun _ => trivial, fun _ => z.property⟩
  have square : IsPullback (pullback.snd i W.ι) (v ≫ pullback.snd q t) (W.ι ≫ q) t :=
    (IsPullback.of_hasPullback i W.ι).flip.paste_vert (IsPullback.of_hasPullback q t)
  have hr : Set.range (s ≫ i) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : (s ≫ i) x ∈ W :=
      (specializes_closedPoint x).mem_open ((s ≫ i) ⁻¹ᵁ W).isOpen hs
    exact ⟨⟨_, hx⟩, rfl⟩
  let h := IsOpenImmersion.lift W.ι (s ≫ i) hr
  let u := pullback.lift s h (IsOpenImmersion.lift_fac W.ι (s ≫ i) hr).symm
  exact {
    U := pullback i W.ι
    j := v
    open_j := inferInstance
    sectionLift := u
    factor := pullback.lift_fst _ _ _
    smooth := MorphismProperty.of_isPullback (P := @Smooth) square inferInstance }

variable {R K : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Field K]
  {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev q := F.projection
private abbrev mark {S : Scheme.{0}} (t : S ⟶ Spec (CommRingCat.of R)) :=
  cartesianMarks (q F) t F.marks F.section_eq

set_option maxHeartbeats 1200000 in
-- All comparisons take place on the very same field-valued pullback with its original marks.
/-- The ordered points specialize simultaneously, remain mutually disjoint, miss all original
markings, and have smooth neighbourhoods over the new local base. -/
theorem exists_actualSimultaneousPrestableSmoothMarks (hb : b (closedPoint K) = closedPoint R)
    {m : ℕ} (a : Fin m → (Spec (CommRingCat.of K) ⟶ pullback (q F) b))
    (ha : ∀ i, a i ≫ pullback.snd (q F) b = 𝟙 _)
    (hsep : Function.Injective (fun i => a i (closedPoint K)))
    (havoid : ∀ i j, a i (closedPoint K) ≠ mark F b j (closedPoint K))
    (hsmooth : letI := F.lfp
               ∀ i, pullback.fst (q F) b (a i (closedPoint K)) ∈ F.projection.smoothLocus) :
    ∃ (A : CommRingCat.{0}) (_ : IsLocalRing A)
      (t : Spec A ⟶ Spec (CommRingCat.of R)) (w : A ⟶ CommRingCat.of K)
      (s : Fin m → (Spec A ⟶ pullback (q F) t)),
      IsNoetherianRing A ∧ (Spec.preimage t).hom.FaithfullyFlat ∧ IsLocalHom w.hom ∧
      Spec.map w ≫ t = b ∧
      (∀ i, s i ≫ pullback.snd (q F) t = 𝟙 _ ∧
        Spec.map w ≫ s i ≫ pullback.fst (q F) t = a i ≫ pullback.fst (q F) b) ∧
      Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) ∧
      (∀ i j, Disjoint (Set.range (s i)) (Set.range (mark F t j))) ∧
      ∀ i, Nonempty (SmoothSectionNeighbourhood (pullback.snd (q F) t) (s i)) := by
  let : IsProper (q F) := F.proper
  let : Flat (q F) := F.flat
  let : LocallyOfFinitePresentation (q F) := F.lfp
  have hover (i : Fin m) : (a i ≫ pullback.fst (q F) b) ≫ q F = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ha, Category.id_comp]
  obtain ⟨A, hA, t, w, s, hnoeth, hflat, hw, hwt, hs⟩ :=
    exists_actualSimultaneousClosedFibreSections (q F) b hb
      (fun i => a i ≫ pullback.fst (q F) b) hover
  let : IsLocalRing A := hA
  let : IsLocalHom w.hom := hw
  refine ⟨A, hA, t, w, s, hnoeth, hflat, hw, hwt, hs, ?_, ?_, ?_⟩
  · exact fun i j hij =>
      actualSimultaneousClosedFibreSections_disjoint w (q F) t b hwt (s i) (s j)
        (hs i).1 (hs j).1 (a i) (a j) (ha i) (ha j) (hs i).2 (hs j).2 (hsep.ne hij)
  · intro i j
    apply actualSimultaneousClosedFibreSections_disjoint w (q F) t b hwt (s i) (mark F t j)
      (hs i).1 (cartesianMarks_snd _ _ _ _ _) (a i) (mark F b j) (ha i)
      (cartesianMarks_snd _ _ _ _ _) (hs i).2 _ (havoid i j)
    rw [mark, mark, cartesianMarks_fst, cartesianMarks_fst, ← Category.assoc, hwt]
  · intro i
    refine ⟨smooth_section_of_original_value (q F) t (s i) ?_⟩
    have hi := congrArg (fun p : Spec (CommRingCat.of K) ⟶ F.curve => p (closedPoint K)) (hs i).2
    change pullback.fst (q F) t (s i (Spec.map w (closedPoint K))) =
      pullback.fst (q F) b (a i (closedPoint K)) at hi
    rw [Spec_closedPoint] at hi
    rw [hi]
    exact hsmooth i

end SimultaneousPrestableSmoothMarks

section PrestableFibreSmoothWindow

/-! A finite exceptional set for taking poles inside the original relative smooth locus. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

variable {X S : Scheme.{0}}

private theorem flat_preserves_component_generic (f : X ⟶ S) [Flat f]
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) {x : X} (hx : IsGenericPoint x Z) :
    ∃ C ∈ irreducibleComponents S, IsGenericPoint (f x) C := by
  let C := irreducibleComponent (f x)
  have hC : C ∈ irreducibleComponents S := irreducibleComponent_mem_irreducibleComponents _
  obtain ⟨y, hy⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  have hyx : y ⤳ f x := hy.specializes mem_irreducibleComponent
  obtain ⟨u, hu, hfu⟩ := Flat.generalizingMap f hyx
  have hle : Z ⊆ closure {u} :=
    (hx.mem_closed_set_iff isClosed_closure).mp (specializes_iff_mem_closure.mp hu)
  have hge : closure {u} ⊆ Z := hZ.2 isIrreducible_singleton.closure hle
  have he : x = u := hx.eq (show IsGenericPoint u Z from hge.antisymm hle)
  exact ⟨C, hC, by rw [he, hfu]; exact hy⟩

private theorem smooth_of_fibre_point (q : X ⟶ S) [Flat q] [LocallyOfFinitePresentation q]
    (x : X) (y : S) (z : q.fiber y) (hz : q.fiberι y z = x)
    (hs : ((q.fiberToSpecResidueField y).stalkMap z).hom.FormallySmooth) :
    x ∈ q.smoothLocus := by
  have hxy : q x = y := by
    rw [← hz, ← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  subst y
  have he : z = q.asFiber x := by
    apply (q.fiberι (q x)).isEmbedding.injective
    rw [hz, Scheme.Hom.fiberι_asFiber]
  subst z
  exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus q x hs

set_option maxHeartbeats 1350000 in
-- The component comparison uses both the residue fibre and its given field extension.
/-- For any field extension of a residue field of the base, only finitely many geometric
points of the given fibre can land outside the smooth locus of the original family. -/
theorem actualPrestableGeometricFibre_outsideRelativeSmooth_finite
    {g n : ℕ} (F : PointedPrestableFamily S g n) (y : S)
    (K : Type) [Field K] [Algebra (S.residueField y) K] :
    letI := F.lfp
    let b := Spec.map (CommRingCat.ofHom (algebraMap (S.residueField y) K)) ≫
      S.fromSpecResidueField y
    ((pullback.fst F.projection b ⁻¹ᵁ F.projection.smoothLocus :
      Set ↥(pullback F.projection b))ᶜ).Finite := by
  let q := F.projection
  let : Flat q := F.flat
  let : LocallyOfFinitePresentation q := F.lfp
  let r := S.fromSpecResidueField y
  let k := Spec.map (CommRingCat.ofHom (algebraMap (S.residueField y) K))
  let b := k ≫ r
  let p := pullback.snd q b
  let j := actualFibreFieldProjection (K := S.residueField y) (L := K) q r
  have hk : Flat k := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let : Flat j := MorphismProperty.of_isPullback (P := @Flat)
    (actualFibreFieldProjection_isPullback (K := S.residueField y) (L := K) q r).flip hk
  let : IsProper p := (F.geometricFibres K b).proper
  let : IsLocallyNoetherian (pullback q b) := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace ↥(pullback q b) := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian (pullback q b) := ⟨⟩
  have hj : j ≫ pullback.fst q r = pullback.fst q b := by
    change ((iteratedPullbackIso q r k).inv ≫ pullback.fst (pullback.snd q r) k) ≫
      pullback.fst q r = pullback.fst q b
    rw [Category.assoc, ← iteratedPullbackIso_fst q r k, Iso.inv_hom_id_assoc]
  apply actualNodalCurve_outsideGenericOpen_finite p (F.geometricFibres K b).nodal
    (pullback.fst q b ⁻¹ᵁ q.smoothLocus)
  intro Z hZ
  let x := hZ.1.genericPoint
  obtain ⟨C, hC, hx⟩ := flat_preserves_component_generic j hZ
    (hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ))
  have hs := actualNodal_componentGenericPoint_mem_smoothLocus (pullback.snd q r)
    (F.geometricFibres (S.residueField y) r).nodal hC hx
  exact smooth_of_fibre_point q (pullback.fst q b x) y (j x)
    (congrArg (fun a : pullback q b ⟶ F.curve => a x) hj) hs

end PrestableFibreSmoothWindow

section PoleSupportCartesian

/-! Retaining one and the same geometric fibre when lifting a finite tuple of points. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {S T X Y L : Scheme.{0}} {r : ℕ}

set_option maxHeartbeats 900000 in
-- The two Cartesian squares compare the actual family and the actual marked arrows.
/-- The geometric curve on which the pole basis was chosen is itself a Cartesian
fibre of the new family. Each lifted mark pulls back to its prescribed point. -/
theorem exists_actualPoleTuple_cartesian
    (q : X ⟶ S) (b : L ⟶ S) (t : T ⟶ S) (w : L ⟶ T) (hwt : w ≫ t = b)
    (a : Fin r → (L ⟶ pullback q b)) (ha : ∀ i, a i ≫ pullback.snd q b = 𝟙 _)
    (s : Fin r → (T ⟶ pullback q t))
    (hs : ∀ i, s i ≫ pullback.snd q t = 𝟙 _ ∧
      w ≫ s i ≫ pullback.fst q t = a i ≫ pullback.fst q b) :
    ∃ h : pullback q b ⟶ pullback q t,
      IsPullback h (pullback.snd q b) (pullback.snd q t) w ∧
      ∀ i, IsPullback w (a i) (s i) h := by
  let h := pullback.lift (pullback.fst q b) (pullback.snd q b ≫ w)
    (show pullback.fst q b ≫ q = (pullback.snd q b ≫ w) ≫ t by
      rw [pullback.condition, Category.assoc, hwt])
  have h₁ : h ≫ pullback.fst q t = pullback.fst q b := pullback.lift_fst _ _ _
  have h₂ : h ≫ pullback.snd q t = pullback.snd q b ≫ w := pullback.lift_snd _ _ _
  have big : IsPullback (h ≫ pullback.fst q t) (pullback.snd q b) q (w ≫ t) := by
    rw [h₁, hwt]
    exact IsPullback.of_hasPullback q b
  have H := big.of_right h₂ (IsPullback.of_hasPullback q t)
  refine ⟨h, H, fun i => ?_⟩
  have hi : w ≫ s i = a i ≫ h := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, (hs i).2]
    · rw [Category.assoc, (hs i).1, Category.assoc, h₂, ← Category.assoc, ha,
        Category.id_comp, Category.comp_id]
  have hrect : IsPullback w (a i ≫ pullback.snd q b) (s i ≫ pullback.snd q t) w := by
    rw [ha, (hs i).1]
    exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  exact hrect.of_bot hi H

/-- Set-theoretic support is read from the same scheme-theoretic Cartesian squares.
The geometric source has just one point for each mark. -/
theorem actualPoleTuple_preimage_support {K : Type} [Field K]
    (w : Spec (CommRingCat.of K) ⟶ T) (h : Y ⟶ X)
    (a : Fin r → (Spec (CommRingCat.of K) ⟶ Y)) (s : Fin r → (T ⟶ X))
    (H : ∀ i, IsPullback w (a i) (s i) h) :
    h ⁻¹' (⋃ i, Set.range (s i)) = Set.range (fun i => a i (IsLocalRing.closedPoint K)) := by
  let : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  ext y
  constructor
  · intro hy
    change h y ∈ ⋃ i, Set.range (s i) at hy
    obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp hy
    obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := s i) (g := h) x y hx
    let u := (H i).isoPullback.inv z
    have hu : a i u = y := by
      change ((H i).isoPullback.inv ≫ a i) z = y
      rwa [(H i).isoPullback_inv_snd]
    exact ⟨i, (congrArg (a i) (Subsingleton.elim _ u)).trans hu⟩
  · rintro ⟨i, rfl⟩
    refine Set.mem_iUnion.mpr ⟨i, w (IsLocalRing.closedPoint K), ?_⟩
    exact congrArg (fun e : Spec (CommRingCat.of K) ⟶ X => e (IsLocalRing.closedPoint K)) (H i).w

/-- Transfer the two nonempty component tests to the literal pullback used by
the relative finiteness criterion. The open and its complement are both preserved. -/
theorem actualPoleComponentTest_of_cartesian
    (q : X ⟶ S) (b : T ⟶ S) (h : Y ⟶ X) (p : Y ⟶ T) (H : IsPullback h p q b)
    (B : X.Opens) (hB : ∀ C ∈ irreducibleComponents Y, ∃ x ∈ C, ∃ y ∈ C,
      h x ∈ B ∧ h y ∉ B) :
    ∀ Z ∈ irreducibleComponents ↥(pullback q b : Scheme.{0}), ∃ x ∈ Z, ∃ y ∈ Z,
      pullback.fst q b x ∈ B ∧ pullback.fst q b y ∉ B := by
  intro Z hZ
  obtain ⟨z, hz⟩ := hZ.1.nonempty
  let e := H.isoPullback
  have he : e.hom (e.inv z) = z :=
    congrArg (fun a : pullback q b ⟶ pullback q b => a z) e.inv_hom_id
  have hi := preimage_mem_irreducibleComponents hZ e.hom.isOpenEmbedding
    ⟨z, hz, e.inv z, he⟩
  obtain ⟨x, hx, y, hy, hxB, hyB⟩ := hB _ hi
  refine ⟨e.hom x, hx, e.hom y, hy, ?_⟩
  have hfst (u : Y) : pullback.fst q b (e.hom u) = h u :=
    congrArg (fun a : Y ⟶ X => a u) H.isoPullback_hom_fst
  rw [hfst, hfst]
  exact ⟨hxB, hyB⟩

end PoleSupportCartesian

end WP.AlgebraicGeometry.MarkedCurves
