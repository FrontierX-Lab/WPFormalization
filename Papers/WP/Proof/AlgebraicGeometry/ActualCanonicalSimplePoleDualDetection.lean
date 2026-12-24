import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleAttachment
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleIdealDual

/-! Detection of the pole pairing in the ideal dual after taking the
original geometric fibre of the canonical contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualMarkSimplePole

variable {S X Y : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ]
    (c : X ⟶ Y) (B : Y.affineOpens) [IsClosedImmersion (σ ≫ c)]
    (s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val))

private abbrev I := (σ ≫ c).ker.ideal B
private abbrev A := Γ(Y, B.val)
private abbrev V := (c ⁻¹ᵁ B.val) ⊓ actualSectionComplement σ
private abbrev off := offMark (σ := σ) c B

omit [IsClosedImmersion σ] in
private theorem sectionEquation {z : Y} (hz : z ∈ B.val)
    (hn : z ∉ Set.range (σ ≫ c)) :
    ∃ a : I (σ := σ) c B, z ∈ Y.basicOpen a.val := by
  by_contra! h
  apply hn
  rw [← (σ ≫ c).isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
  change z ∈ (σ ≫ c).ker.support
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := B) hz, Scheme.mem_zeroLocus_iff]
  exact fun r hr => h ⟨r,hr⟩

omit [IsClosedImmersion (σ ≫ c)] in
private theorem off_basic (r : A B) :
    X.basicOpen (off (σ := σ) c B r) = V (σ := σ) c B ⊓ c ⁻¹ᵁ Y.basicOpen r := by
  change X.basicOpen (X.presheaf.map (homOfLE (inf_le_left :
    V (σ := σ) c B ≤ c ⁻¹ᵁ B.val)).op (c.app B.val r)) = _
  rw [X.basicOpen_res, Scheme.preimage_basicOpen]

set_option maxHeartbeats 1250000 in
-- On the retained open we test the pairing against an equation not vanishing at the point.
omit [IsClosedImmersion (σ ≫ c)] in
private theorem off_difference
    (τ : Module.Dual (A B) (I (σ := σ) c B))
    (hτ : ∀ a, off (σ := σ) c B (τ a) = off (σ := σ) c B a.val * s.f)
    (r : A B) {z : X} (hz : z ∈ X.basicOpen (s.f - off (σ := σ) c B r))
    (a : I (σ := σ) c B) (ha : c z ∈ Y.basicOpen a.val) :
    c z ∈ Y.basicOpen (τ a - r * a.val) := by
  have h : z ∈ V (σ := σ) c B := (X.basicOpen_le _) hz
  have h' : z ∈ X.basicOpen (off (σ := σ) c B a.val) := by
    rw [off_basic]
    exact ⟨h,ha⟩
  have h'' : z ∈ X.basicOpen (off (σ := σ) c B (τ a - r * a.val)) := by
    rw [map_sub, map_mul, hτ, mul_comm _ (off (σ := σ) c B a.val), ← mul_sub,
      X.basicOpen_mul]
    exact ⟨h',hz⟩
  rw [off_basic] at h''
  exact h''.2

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev v := pullback.fst F.prestable.projection y
private abbrev x := (cartesianStableFamily F y).prestable.marks 0 (IsLocalRing.closedPoint K)

set_option maxHeartbeats 2300000 in
-- The nonzero point lies outside the exceptional component, hence away from the old mark.
/-- The actual pole pairing cannot reduce to multiplication by a single
regular coefficient on the geometric fibre of the contracted curve. -/
theorem actualCanonicalSimplePole_dual_not_scalar {Y : Scheme.{0}}
    (c : F.prestable.curve ⟶ Y) (B : Y.affineOpens)
    [IsClosedImmersion (F.prestable.marks 0 ≫ c)]
    (s : @ActualMarkSimplePole _ _ (F.prestable.marks 0)
      (stableMarked_section_isClosedImmersion F 0) (c ⁻¹ᵁ B.val))
    (τ : Module.Dual Γ(Y,B.val) ((F.prestable.marks 0 ≫ c).ker.ideal B))
    (hτ : letI := stableMarked_section_isClosedImmersion F 0
      ∀ a, offMark (σ := F.prestable.marks 0) c B (τ a) =
        offMark (σ := F.prestable.marks 0) c B a.val * s.f)
    (Z : IrreducibleComponent (C F y)) (hx : x F y ∈ Z.val)
    (hZ : ∀ z, (v F y ≫ c) z ∈ Set.range (F.prestable.marks 0 ≫ c) ↔ z ∈ Z.val)
    (r : Γ(Y,B.val)) : ∃ a, (v F y ≫ c).app B.val (τ a - r * a.val) ≠ 0 := by
  let : IsClosedImmersion (F.prestable.marks 0) := stableMarked_section_isClosedImmersion F 0
  let i := actualReducedCurveComponentι Z
  have hi : (i ≫ v F y) ⁻¹ᵁ (c ⁻¹ᵁ B.val) = ⊤ := by
    have hR : Set.range i = Z.val := by
      unfold i
      rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
      rfl
    apply top_unique
    intro z _
    obtain ⟨t,ht⟩ := (hZ (i z)).mpr (hR ▸ Set.mem_range_self z)
    change (v F y ≫ c) (i z) ∈ B.val
    rw [← ht]
    exact s.inside (s.covers (Set.mem_range_self t))
  obtain ⟨z,hn,hz⟩ := actualSimplePoleComponent_differs_off_component
    F y s Z hx hi (c.app B.val r)
  have hv : v F y z ∈ F.prestable.curve.basicOpen
      (s.f - offMark (σ := F.prestable.marks 0) c B r) := hz
  have hu : (v F y ≫ c) z ∈ B.val := ((F.prestable.curve.basicOpen_le _) hv).1
  obtain ⟨a,ha⟩ := sectionEquation (σ := F.prestable.marks 0) c B hu (mt (hZ z).mp hn)
  have hp := off_difference c B s τ hτ r hv a ha
  refine ⟨a,fun h => ?_⟩
  have he : z ∈ (pullback F.prestable.projection y).basicOpen
      ((v F y ≫ c).app B.val (τ a - r * a.val)) := by
    rw [← Scheme.preimage_basicOpen]
    exact hp
  rw [h, Scheme.basicOpen_zero] at he
  exact he

section Image

variable [IsNoetherianRing R] [Algebra ℂ R]
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (l : Fin D.size) : F.prestable.curve.Opens := (D.opens l).val
private abbrev u (l j : Fin D.size) : Γ(F.prestable.curve, O F D l ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame l j
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun l j => (actualOpenFrameTransition (O F D) D.frame l j).isUnit)
private abbrev q := (a F D).imageι ≫ gradedProjToCoefficients
  (actualAffineSectionRing_grade (p F) (O F D) (u F D))
private abbrev d := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun l => (D.opens l).property) h

private theorem image_over : d F D h ≫ q F D = p F :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
    (O F D) D.frame D.covers (fun l => (D.opens l).property) h).2.2.2.1

variable [Algebra ℂ K] [CharZero K] [Algebra R K]
private abbrev t := Spec.algebraMap R K
private abbrev G := cartesianStableFamily F (t (R := R) (K := K))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
-- The retained point is Cartesian on the canonical image, not just an equality of closed points.
/-- Over a geometric field for which the canonical map is not an isomorphism,
the pole form remains distinct from every coefficient even after restriction
of its evaluations to the original geometric fibre. -/
theorem actualCanonicalSimplePole_geometricDualDetection
    (D' : ActualStableCanonicalFiniteFramesArbitraryBase (G F (K := K)))
    (hn : ¬ IsIso (d (G F (K := K)) D' h)) (B : (a F D).image.affineOpens)
    (s : @ActualMarkSimplePole _ _ (F.prestable.marks 0)
      (stableMarked_section_isClosedImmersion F 0) (d F D h ⁻¹ᵁ B.val))
    (τ : Module.Dual Γ((a F D).image,B.val) ((F.prestable.marks 0 ≫ d F D h).ker.ideal B))
    (hτ : letI := stableMarked_section_isClosedImmersion F 0
      ∀ a, offMark (σ := F.prestable.marks 0) (d F D h) B (τ a) =
        offMark (σ := F.prestable.marks 0) (d F D h) B a.val * s.f)
    (r : Γ((a F D).image,B.val)) :
    ∃ a, (v F (t (K := K)) ≫ d F D h).app B.val (τ a - r * a.val) ≠ 0 := by
  let y := t (R := R) (K := K)
  let C' := G F (K := K)
  let c := d F D h
  let c' := d C' D' h
  let σ := F.prestable.marks 0
  let σ' := C'.prestable.marks 0
  let mark' := σ' ≫ c'
  let mark₀ := σ ≫ c
  have hs : mark₀ ≫ q F D = 𝟙 _ := by
    rw [show mark₀ = σ ≫ d F D h from rfl,Category.assoc,image_over]
    exact F.prestable.section_eq 0
  have hs' : mark' ≫ q C' D' = 𝟙 _ := by
    rw [show mark' = σ' ≫ d C' D' h from rfl,Category.assoc,image_over]
    exact C'.prestable.section_eq 0
  let : IsSeparated (q F D) := by unfold q gradedProjToCoefficients; infer_instance
  let : IsClosedImmersion mark₀ := by
    let : IsClosedImmersion (mark₀ ≫ q F D) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp _ (q F D)
  let m := MarkedFamilyIso.refl C'.prestable.projection C'.prestable.marks
  obtain ⟨b,H,hb⟩ :=
    actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso F D C' D' m h
  have hc : c' ≫ b = v F y ≫ c := hb.trans (congrArg (· ≫ c) (Category.id_comp (v F y)))
  have ht : mark' ≫ b = y ≫ mark₀ := by
    have he : σ' ≫ v F y = y ≫ σ :=
      cartesianMarks_fst (p F) y F.prestable.marks F.prestable.section_eq 0
    rw [show mark' = σ' ≫ c' from rfl,Category.assoc,hc,← Category.assoc,he,Category.assoc]
  have hO : IsPullback (mark' ≫ q C' D') y y (mark₀ ≫ q F D) := by
    rw [hs,hs']
    exact IsPullback.id_horiz y
  have hP : IsPullback mark' y b mark₀ := hO.of_right ht H.flip
  have hr : Set.range mark' = b ⁻¹' Set.range mark₀ := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback hP.flip (Set.univ : Set (Spec (CommRingCat.of R)))
  obtain ⟨Z,hx,hZ⟩ := (actualCanonicalField_dichotomy C' D' h).resolve_left hn
  refine actualCanonicalSimplePole_dual_not_scalar F y c B s τ hτ Z hx ?_ r
  intro z
  change (v F y ≫ c) z ∈ Set.range mark₀ ↔ z ∈ Z.val
  rw [← hc]
  change c' z ∈ b ⁻¹' Set.range mark₀ ↔ _
  rw [← hr, Set.range_eq_singleton (fun w => congrArg mark' (Subsingleton.elim w
    (IsLocalRing.closedPoint K))), Set.mem_singleton_iff]
  change c' z = c' (x F y) ↔ _
  exact ⟨fun h' => ((hZ _ _).mp h').elim (fun e => e.symm ▸ hx) And.left,
    fun h' => (hZ _ _).mpr (Or.inr ⟨h',hx⟩)⟩

end Image

end WP.AlgebraicGeometry.MarkedCurves
