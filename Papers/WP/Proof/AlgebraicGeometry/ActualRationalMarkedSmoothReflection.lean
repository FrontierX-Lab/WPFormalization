import Papers.WP.Proof.AlgebraicGeometry.ActualRationalMarkSmoothDescent

/-! The original marked sections of a rational family lie in its smooth
locus when their actual pullbacks to the covering family do. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private def cartesianMarkSmoothNeighbourhood {S T X : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (f : T ⟶ S) (s : Fin n → (S ⟶ X))
    (hs : ∀ i, s i ≫ p = 𝟙 S) (i : Fin n) (N : SmoothSectionNeighbourhood p (s i)) :
    SmoothSectionNeighbourhood (pullback.snd p f) (cartesianMarks p f s hs i) := by
  let v := pullback.fst (pullback.fst p f) N.j
  let _ : IsOpenImmersion N.j := N.open_j
  let _ : Smooth (N.j ≫ p) := N.smooth
  have square : IsPullback (pullback.snd (pullback.fst p f) N.j) (v ≫ pullback.snd p f)
      (N.j ≫ p) f :=
    (IsPullback.of_hasPullback (pullback.fst p f) N.j).flip.paste_vert
      (IsPullback.of_hasPullback p f)
  let lift := pullback.lift (cartesianMarks p f s hs i) (f ≫ N.sectionLift) (by
    rw [cartesianMarks_fst, Category.assoc, N.factor])
  exact {
    U := _
    j := v
    open_j := inferInstance
    sectionLift := lift
    factor := pullback.lift_fst _ _ _
    smooth := MorphismProperty.of_isPullback (P := @Smooth) square inferInstance }

private def transportedMarkSmoothNeighbourhood {S X Y : Scheme.{0}} {n : ℕ}
    {p : X ⟶ S} {q : Y ⟶ S} {s : Fin n → (S ⟶ X)} {t : Fin n → (S ⟶ Y)}
    (e : MarkedFamilyIso p q s t) (i : Fin n) (N : SmoothSectionNeighbourhood p (s i)) :
    SmoothSectionNeighbourhood q (t i) := by
  let _ : IsOpenImmersion N.j := N.open_j
  refine {
    U := N.U
    j := N.j ≫ e.iso.hom
    open_j := inferInstance
    sectionLift := N.sectionLift
    factor := ?_
    smooth := ?_ }
  · rw [← Category.assoc, N.factor, e.marks]
  · rw [Category.assoc, e.hom_over]
    exact N.smooth

private theorem smooth_mark_stalk {S X : Scheme.{0}} (p : X ⟶ S) (s : S ⟶ X)
    (N : SmoothSectionNeighbourhood p s) (y : S) :
    (p.stalkMap (s y)).hom.FormallySmooth := by
  let _ : IsOpenImmersion N.j := N.open_j
  let _ : Smooth (N.j ≫ p) := N.smooth
  have h : (N.sectionLift y) ∈ (N.j ≫ p).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]
    exact trivial
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp,
    RingHom.FormallySmooth.respectsIso.cancel_right_isIso] at h
  have he : N.j (N.sectionLift y) = s y :=
    congrArg (fun a : S ⟶ X => a y) N.factor
  exact Eq.mp (congrArg (fun x : X => (p.stalkMap x).hom.FormallySmooth) he) h

set_option maxHeartbeats 1000000 in
-- Compare the actual residue fibre, its covering lift, and the original marked point.
/-- The original sections are smooth at every point once the Cartesian
marked family over a surjective locally finite type cover is smooth along them. -/
theorem original_rational_mark_mem_smoothLocus {S T X : Scheme.{0}} {n : ℕ}
    (qS : S ⟶ Spec (CommRingCat.of ℚ)) (p : X ⟶ S)
    [LocallyOfFinitePresentation p] [Flat p] (u : T ⟶ S)
    [Surjective u] [LocallyOfFiniteType u]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    (i : Fin n) (N : SmoothSectionNeighbourhood (pullback.snd p u) (cartesianMarks p u s hs i))
    (a : S) : s i a ∈ p.smoothLocus := by
  let x := s i a
  let K := S.residueField (p x)
  let y : Spec (CommRingCat.of K) ⟶ S := S.fromSpecResidueField (p x)
  obtain ⟨c, _⟩ := Spec.map_surjective (y ≫ qS)
  let _ : CharZero K := charZero_of_injective_ringHom c.hom.injective
  obtain ⟨L, hL, alg, hDim, _, z, hz⟩ := exists_finiteSeparableField_lift_of_perfectField u K y
  let _ : Field L := hL
  let _ : Algebra K L := alg
  let _ : FiniteDimensional K L := hDim
  let k := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let N₁ := cartesianMarkSmoothNeighbourhood (pullback.snd p u) z
    (cartesianMarks p u s hs) (cartesianMarks_snd p u s hs) i N
  have N₂ := transportedMarkSmoothNeighbourhood (iteratedCartesianMarkedIso p u z s hs) i N₁
  rw [hz] at N₂
  let mL := cartesianMarks p (k ≫ y) s hs i
  let mK := cartesianMarks p y s hs i
  let w := mL (IsLocalRing.closedPoint L)
  have hUp : ((pullback.snd p (k ≫ y)).stalkMap w).hom.FormallySmooth :=
    smooth_mark_stalk _ mL N₂ _
  let g := actualFibreFieldProjection (L := L) p y
  let E := iteratedCartesianMarkedIso p y k s hs
  have hInv : mL ≫ E.iso.inv =
      cartesianMarks (pullback.snd p y) k (cartesianMarks p y s hs)
        (cartesianMarks_snd p y s hs) i := E.symm.marks i
  have hMarks : mL ≫ g = k ≫ mK := by
    change mL ≫ E.iso.inv ≫ pullback.fst (pullback.snd p y) k = k ≫ mK
    rw [← Category.assoc, hInv, cartesianMarks_fst]
  have hEq : g w = mK (IsLocalRing.closedPoint K) := by
    have h := congrArg (fun j : Spec (CommRingCat.of L) ⟶ pullback p y =>
      j (IsLocalRing.closedPoint L)) hMarks
    change g w = mK (k (IsLocalRing.closedPoint L)) at h
    have hk : k (IsLocalRing.closedPoint L) = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    rwa [hk] at h
  let _ : LocallyOfFinitePresentation (pullback.snd p y) :=
    MorphismProperty.pullback_snd p y inferInstance
  let _ : LocallyOfFinitePresentation (pullback.snd p (k ≫ y)) :=
    MorphismProperty.pullback_snd p (k ≫ y) inferInstance
  have hF := rationalPoint_stalk_formallySmooth_of_algebraicFieldPullback
    (actualFibreFieldProjection_isPullback (L := L) p y)
    mK (cartesianMarks_snd p y s hs i) w hEq hUp
  have hx : mK (IsLocalRing.closedPoint K) = p.asFiber x := by
    apply (p.fiberι (p x)).isEmbedding.injective
    rw [Scheme.Hom.fiberι_asFiber]
    have h := congrArg (fun j : Spec (CommRingCat.of K) ⟶ X =>
      j (IsLocalRing.closedPoint K)) (cartesianMarks_fst p y s hs i)
    change (p.fiberι (p x)) (mK (IsLocalRing.closedPoint K)) =
      s i (y (IsLocalRing.closedPoint K)) at h
    rw [h, show y (IsLocalRing.closedPoint K) = p x from S.fromSpecResidueField_apply _ _]
    have ha := congrArg (fun j : S ⟶ S => j a) (hs i)
    exact congrArg (s i) ha
  rw [hx] at hF
  exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus p x hF

/-- The original actual marked section factors through a smooth open of
the descended original flat scheme. -/
def originalRationalMarkSmoothNeighbourhood {S T X : Scheme.{0}} {n : ℕ}
    (qS : S ⟶ Spec (CommRingCat.of ℚ)) (p : X ⟶ S)
    [LocallyOfFinitePresentation p] [Flat p] (u : T ⟶ S)
    [Surjective u] [LocallyOfFiniteType u]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    (i : Fin n) (N : SmoothSectionNeighbourhood (pullback.snd p u) (cartesianMarks p u s hs i)) :
    SmoothSectionNeighbourhood p (s i) := by
  let V := p.smoothLocus
  have hr : Set.range (s i) ⊆ Set.range V.ι := by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨s i a, original_rational_mark_mem_smoothLocus qS p u s hs i N a⟩, rfl⟩
  refine {
    U := V
    j := V.ι
    open_j := inferInstance
    sectionLift := IsOpenImmersion.lift V.ι (s i) hr
    factor := IsOpenImmersion.lift_fac _ _ _
    smooth := ?_ }
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  ext z
  exact ⟨fun _ => trivial, fun _ => z.property⟩

end WP.AlgebraicGeometry.MarkedCurves
