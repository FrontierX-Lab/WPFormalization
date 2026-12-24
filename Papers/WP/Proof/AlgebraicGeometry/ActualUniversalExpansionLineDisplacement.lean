import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSoclePullback
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionSocleLine

/-! An infinitesimal kernel on the expanded family would induce a nontrivial
natural displacement of the actual exceptional line fixing its two attachments
and its new marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.ProjectiveNodeComponents
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)

private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev u := (E F s).prestable.projection
private abbrev p := F.prestable.projection
private abbrev c := actualUniversalExpansionToOriginal F s
private abbrev G {T : Scheme.{0}} (y : T ⟶ S) := cartesianStableFamily (E F s) y
private abbrev r {T : Scheme.{0}} (y : T ⟶ S) := pullback.fst (u F s) y
private abbrev C {T : Scheme.{0}} (y : T ⟶ S) := actualUniversalExpansionBaseChange F s hs y
private abbrev m {T : Scheme.{0}} (y : T ⟶ S) :=
  actualContractionBaseChangedMark F.prestable.projection s hs y
private abbrev n {T : Scheme.{0}} (y : T ⟶ S) := (G F s y).prestable.marks 0

variable {K : Type} [Field K] {T : Scheme.{0}} (y : T ⟶ S) (v : Spec (CommRingCat.of K) ⟶ T)

private abbrev e := actualExpansionGeometricProjection F s y v
private abbrev π := NonzeroProjectiveLine.lineStructureMorphism K
local notation "k₀" => IsLocalRing.closedPoint K

private theorem efst : e F s y v ≫ r F s y = r F s (v ≫ y) := by
  unfold e actualExpansionGeometricProjection r
  rw [Category.assoc, ← iteratedPullbackIso_fst (u F s) y v, Iso.inv_hom_id_assoc]

private theorem esnd : e F s y v ≫ pullback.snd (u F s) y =
    pullback.snd (u F s) (v ≫ y) ≫ v := by
  unfold e actualExpansionGeometricProjection
  rw [Category.assoc, pullback.condition, ← iteratedPullbackIso_snd,
    ← Category.assoc, Iso.inv_hom_id_assoc]

private theorem emark : n F s (v ≫ y) ≫ e F s y v = v ≫ n F s y := by
  let P := (E F s).prestable
  let M := iteratedCartesianMarkedIso (u F s) y v P.marks P.section_eq
  have h : n F s (v ≫ y) ≫ (iteratedPullbackIso (u F s) y v).inv =
      cartesianMarks (pullback.snd (u F s) y) v
        (G F s y).prestable.marks (G F s y).prestable.section_eq 0 := M.symm.marks 0
  rw [e, actualExpansionGeometricProjection, ← Category.assoc, h, cartesianMarks_fst]

variable (L : ActualCanonicalExceptionalLine
    (C F s hs (v ≫ y)) (m F s hs (v ≫ y)) (n F s (v ≫ y)))

set_option maxHeartbeats 1400000 in
-- Reassociate the two contraction squares on their actual pullback projections.
/-- The geometric exceptional line is also a literal Cartesian fibre of
the contraction on the intermediate test. -/
theorem actualUniversalExpansion_line_isPullback :
    IsPullback (L.j ≫ e F s y v) π (C F s hs y) (v ≫ m F s hs y) := by
  have outer := L.cartesian.paste_horiz (actualUniversalExpansionBaseChange_isPullback
    F s hs (v ≫ y))
  have h1 : m F s hs (v ≫ y) ≫ pullback.fst (p F) (v ≫ y) =
      (v ≫ m F s hs y) ≫ pullback.fst (p F) y := by
    unfold m actualContractionBaseChangedMark p
    simp only [pullback.lift_fst, Category.assoc]
  have h2 : IsPullback ((L.j ≫ e F s y v) ≫ r F s y) π (c F s)
      ((v ≫ m F s hs y) ≫ pullback.fst (p F) y) := by
    rw [Category.assoc, efst, ← h1]
    exact outer
  apply h2.of_right _ (actualUniversalExpansionBaseChange_isPullback F s hs y)
  apply pullback.hom_ext
  · have hw : C F s hs y ≫ pullback.fst (p F) y = r F s y ≫ c F s := pullback.lift_fst _ _ _
    rw [Category.assoc, hw, ← Category.assoc, h2.w, Category.assoc, Category.assoc, Category.assoc]
  · have hw : C F s hs y ≫ pullback.snd (p F) y = pullback.snd (u F s) y :=
      pullback.lift_snd _ _ _
    have hp : L.j ≫ pullback.snd (u F s) (v ≫ y) = π := by
      rw [← show C F s hs (v ≫ y) ≫ pullback.snd (p F) (v ≫ y) =
        pullback.snd (u F s) (v ≫ y) from pullback.lift_snd _ _ _, ← Category.assoc,
        L.cartesian.w, Category.assoc,
        show m F s hs (v ≫ y) ≫ pullback.snd (p F) (v ≫ y) = 𝟙 _ from
          pullback.lift_snd _ _ _, Category.comp_id]
    rw [Category.assoc, hw, Category.assoc, esnd, ← Category.assoc, hp,
      Category.assoc, Category.assoc, show m F s hs y ≫ pullback.snd (p F) y = 𝟙 _ from
        pullback.lift_snd _ _ _, Category.comp_id]

private theorem maps_off :
    Set.MapsTo (e F s y v)
      (C F s hs (v ≫ y) ⁻¹' ({m F s hs (v ≫ y) k₀} : Set _)ᶜ)
      ((r F s y ≫ c F s) ⁻¹' (Set.range s)ᶜ) := by
  intro z hz h
  apply hz
  have h₁ : Set.range (m F s hs (v ≫ y)) = {m F s hs (v ≫ y) k₀} :=
    Set.range_eq_singleton fun t => congrArg (m F s hs (v ≫ y)) (Subsingleton.elim t k₀)
  have h₂ : Set.range (m F s hs (v ≫ y)) =
      (pullback.fst (p F) (v ≫ y)) ⁻¹' Set.range s := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback
        (actualContractionBaseChangedMark_isPullback (p F) s hs (v ≫ y)) (Set.univ : Set S)
  rw [← h₁, h₂, Set.mem_preimage, ← Scheme.Hom.comp_apply,
    show C F s hs (v ≫ y) ≫ pullback.fst (p F) (v ≫ y) =
      r F s (v ≫ y) ≫ c F s from pullback.lift_fst _ _ _, ← efst F s y v, Category.assoc]
  exact h

private abbrev red {B : Type} [CommRing B] (x : B) :=
  actualSocleArrow (Ideal.Quotient.mk (Ideal.span {x}))

section

variable {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ t ∈ IsLocalRing.maximalIdeal B, t * x = 0)
    {A : Type} [CommRing A] [Algebra B A] [Module.Flat B A]
    (a : E F s ⟶ E F s) (ha : a.iso.hom ≫ c F s = c F s)
    (y : Spec (CommRingCat.of B) ⟶ S) (vB : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of B))

private abbrev b := (cartesianStableFamilyFunctor y).map a

set_option maxHeartbeats 2500000 in
-- The endpoint conditions trace the closure of the open where the original arrow is fixed.
include ha vB in
/-- A nonzero kernel displacement gives a natural infinitesimal displacement
of the geometric exceptional line, fixing its two ends and its new mark.
Every local point whose closed point meets a certain nonempty open moves. -/
theorem actualUniversalExpansion_nonzero_lineDisplacement [IsAlgClosed K]
    (hc : (b F s a y).iso.hom ≫ C F s hs y = C F s hs y)
    (hr : (cartesianStableFamilyFunctor (red x)).map (b F s a y) = 𝟙 _)
    {j : Spec (CommRingCat.of A) ⟶ (G F s y).prestable.curve} [IsOpenImmersion j]
    (hj : j ≫ (G F s y).prestable.projection = Spec.algebraMap B A)
    (H : ActualSocleAffineLift x (b F s a y).iso.hom j) (hne : H.displacement x hx hm hk ≠ 0) :
    ∃ (d : ActualLocalPointDisplacement (π (K := K))) (t : K) (V : Set (projectiveLine K)),
      t ≠ 0 ∧ V.Nonempty ∧ IsOpen V ∧
      d.lift (affinePoint K 0) = Spec.algebraMap K K[ε] ≫ affinePoint K 0 ∧
      d.lift (affinePoint K t) = Spec.algebraMap K K[ε] ≫ affinePoint K t ∧
      d.lift (infinityPoint K) = Spec.algebraMap K K[ε] ≫ infinityPoint K ∧
      ∀ {R : Type} [CommRing R] [_root_.IsReduced R] [IsLocalRing R]
        (w : Spec (CommRingCat.of R) ⟶ projectiveLine K),
        w (IsLocalRing.closedPoint R) ∈ V → d.lift w ≠ Spec.algebraMap R R[ε] ≫ w := by
  obtain ⟨z, t, L, ht, hn, ho, _⟩ :=
    actualUniversalExpansion_socleLine F s hs x hx hm hk a ha y vB hj H hne
  let i := L.j ≫ e F s y vB
  have P := actualUniversalExpansion_line_isPullback F s hs y vB L
  obtain ⟨d, hd⟩ := actualStableMarked_socle_pullback x hx hm hk (G F s y) (b F s a y) hr
    (pullback.snd (p F) y) (C F s hs y) (pullback.lift_snd _ _ _) hc
    i π (vB ≫ m F s hs y) P
  let V := i ⁻¹' (j '' (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)))
  let _ : IsProper (p F) := F.prestable.proper
  let _ : IsClosedImmersion (s ≫ p F) := by rw [show s ≫ p F = 𝟙 S from hs]; infer_instance
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp s (p F)
  let U := (r F s y ≫ c F s) ⁻¹ᵁ
    (⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩ : F.prestable.curve.Opens)
  have hU {W : Scheme.{0}} (k : W ⟶ (G F s y).prestable.curve) (h : ∀ z, k z ∈ U) :
      k ≫ (b F s a y).iso.hom = k :=
    actualUniversalExpansion_kernel_pulled_fixed_off_section F s hs a ha y k h
  have hEnd (w : Spec (CommRingCat.of K) ⟶ projectiveLine K)
      (hw : (w ≫ L.j) k₀ ∈ closure
        (C F s hs (vB ≫ y) ⁻¹' ({m F s hs (vB ≫ y) k₀} : Set _)ᶜ)) :
      d.lift w = Spec.algebraMap K K[ε] ≫ w := by
    apply (actualLocalPointDisplacement_constant_iff P d w).mpr
    have hmapped := map_mem_closure (e F s y vB).continuous hw (maps_off F s hs y vB)
    exact (hd w).constant_closure x hx hm hk (G F s y) (b F s a y) U hU hmapped
  refine ⟨d, L.r, V, L.hr, hn, ho, hEnd _ L.zeroAttachment, ?_, hEnd _ L.infinityAttachment, ?_⟩
  · apply (actualLocalPointDisplacement_constant_iff P d _).mpr
    apply (hd _).constant_mark x hx hm hk (G F s y) (b F s a y) 0
    change (affinePoint K L.r ≫ L.j ≫ e F s y vB) k₀ ∈ Set.range (n F s y)
    rw [← Category.assoc, L.mark, emark]
    exact ⟨vB k₀, rfl⟩
  · intro R _ _ _ w hw hw'
    exact (hd w).nonconstant x hx hm hk (G F s y) (b F s a y) hr hj H z t ht hw
      ((actualLocalPointDisplacement_constant_iff P d w).mp hw')

end

end WP.AlgebraicGeometry.MarkedCurves
