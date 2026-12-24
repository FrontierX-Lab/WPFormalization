import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerProjTransport
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedPseudofunctorDescentProjections

/-! Actual chart pullbacks as equalities of ring homomorphisms. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(F.prestable.curve, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev hu (i j : Fin A.size) := (actualOpenFrameTransition (O F A) A.frame i j).isUnit
private abbrev positive := actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A

private theorem covers (h : positive F A) :
    actualZariskiLineSectionProj_hasPositiveCover (O F A) (u F A) := by
  intro x
  obtain ⟨d, hd, s, _, hx⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, i, hi⟩

private theorem comparisonIso (h : positive F A) :
    IsIso (actualZariskiLineSectionProj_comparison (O F A) (u F A) (hu F A) (covers F A h)) := by
  let : IsProper (q F) := F.prestable.proper
  let : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  exact actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover (O F A) (u F A)
    (fun i => by
      change IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ O F A i)
      rw [top_inf_eq]
      exact (A.opens i).property)
    (fun i j => by
      change IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ (O F A i ⊓ O F A j))
      rw [top_inf_eq]
      exact (A.opens i).property.inf (A.opens j).property)
    (hu F A) (q F) h

variable {T : Type} [CommRing T]

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "piece" => actualStablePowerPiece
local notation "recn" => actualStableLogarithmicGroundProj_reconstruction_arbitraryBase
local notation "pos" => actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase

/-- Projection along an arbitrary affine base arrow, in the chosen logarithmic frames. -/
theorem exists_actualStablePowerProjectionRingHomCharts
    (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (h : pos F (C F)) (h' : pos (cartesianStableFamily F b) (C (cartesianStableFamily F b))) :
    ∃ φ : piece F →+*ᵍ piece (cartesianStableFamily F b),
      φ.toRingHom = pull F b ∧
      ActualGradedChartMorphism φ
        ((recn (cartesianStableFamily F b) (C (cartesianStableFamily F b)) h').hom ≫
          pullback.fst F.prestable.projection b ≫ (recn F (C F) h).inv) := by
  let f := pullback.fst (q F) b
  let G := cartesianStableFamily F b
  let D := C G
  let E := C F
  let : IsIso (actualZariskiLineSectionProj_comparison (O G D) (u G D) (hu G D)
    (covers G D h')) := comparisonIso G D h'
  obtain ⟨φ, hφ, hc⟩ := exists_actualPowerChartMorphism_arbitraryFrames (q F) (q G) f
    (O F E) E.frame (O G D) D.frame
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b)
    E.covers D.covers (covers F E h) (covers G D h')
  have he := RingHom.ext (f := φ.toRingHom) hφ
  have hr : φ.toRingHom = pull F b := he
  refine ⟨φ, hr, ?_⟩
  change ActualGradedChartMorphism φ
    (((actualAffineSectionRing_groundProjIso (q G) (O G D) (u G D)).hom ≫
       inv (actualZariskiLineSectionProj_comparison (O G D) (u G D) (hu G D) (covers G D h'))) ≫
       f ≫ actualZariskiLineSectionProj_comparison (O F E) (u F E) (hu F E) (covers F E h) ≫
       (actualAffineSectionRing_groundProjIso (q F) (O F E) (u F E)).inv)
  rw [Category.assoc]
  exact hc

private theorem markedCharts (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (a : F ≅ H) (hF : pos F (C F)) (hH : pos H (C H)) :
    ∃ φ : piece F →+*ᵍ piece H, φ.toRingHom = forward a ∧
      ActualGradedChartMorphism φ
        ((recn H (C H) hH).hom ≫ a.inv.iso.hom ≫ (recn F (C F) hF).inv) := by
  let q := recn F (C F) hF
  let r := recn H (C H) hH
  let j := actualStableLogarithmicGroundProj_markedIso_arbitraryBase a.inv (C F) (C H)
  have he : j.hom ≫ r.hom = q.hom ≫ a.inv.iso.inv :=
    actualStableLogarithmicGroundProj_markedIso_arbitraryBase_naturality a.inv (C F) (C H) hF hH
  have h : r.hom ≫ a.inv.iso.hom ≫ q.inv = j.inv := by
    apply (cancel_epi j.hom).mp
    rw [← Category.assoc, he, Category.assoc, Iso.inv_hom_id_assoc, q.hom_inv_id, j.hom_inv_id]
  let hdeg := actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade
    a.inv (C F) (C H)
  refine ⟨gradedAlgebraEquivMap (marked a) hdeg, marked_map a, ?_⟩
  rw [h]
  exact actualGradedChartMorphism_map _ (gradedAlgebraEquivMap_irrelevant (marked a) hdeg)

/-- First pull sections to an affine test, then apply a marked arrow over the test. -/
theorem exists_actualStablePowerMarkedRingHomCharts
    (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (H : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (a : cartesianStableFamily F b ≅ H)
    (hF : pos F (C F)) (hY : pos (cartesianStableFamily F b) (C (cartesianStableFamily F b)))
    (hH : pos H (C H)) :
    ∃ φ : piece F →+*ᵍ piece H, φ.toRingHom = (forward a).comp (pull F b) ∧
      ActualGradedChartMorphism φ
        ((recn H (C H) hH).hom ≫ a.inv.iso.hom ≫
          pullback.fst F.prestable.projection b ≫ (recn F (C F) hF).inv) := by
  obtain ⟨φ, e, hp⟩ := exists_actualStablePowerProjectionRingHomCharts F b hF hY
  obtain ⟨ψ, e', hr⟩ := markedCharts (cartesianStableFamily F b) H a hY hH
  refine ⟨ψ.comp φ, ?_, ?_⟩
  · exact congrArg₂ RingHom.comp e' e
  · simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hp.comp hr

variable {D : Type} [CommRing D] [Algebra R D] {I : Type} {d : ℕ}

@[elab_without_expected_type]
private theorem specializePair
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (K : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (hd : 0 < d) (s : I → piece F d) (v : piece F d → piece G d)
    (p : Proj (piece G) ⟶ Proj (piece F))
    (h : actualPowerChartFormula hd (algebraMap R D) s v p)
    (hc : ∀ x : Proj (piece F), ∃ i, x ∈ Proj.basicOpen (piece F) (s i).val)
    (gen : ∀ i, actualPowerRatioGenerates (s i).property)
    (a : piece F →+*ᵍ piece K) (b : piece G →+*ᵍ piece K)
    (q : Proj (piece K) ⟶ Proj (piece F)) (r : Proj (piece K) ⟶ Proj (piece G))
    (hq : ActualGradedChartMorphism a q) (hr : ActualGradedChartMorphism b r)
    (α : ringOf F →+* ringOf K) (β : ringOf G →+* ringOf K)
    (ha : a.toRingHom = α) (hb : b.toRingHom = β)
    (h₀ : ∀ y, α (algebraMap R (ringOf F) y) =
      β (algebraMap D (ringOf G) (algebraMap R D y)))
    (he : ∀ y (hy : y ∈ piece F d), β (v ⟨y, hy⟩).val = α y) :
    r ≫ p = q := by
  subst α β
  exact actualPowerChartFormula_specialize h hc gen hq hr
    (fun x => (h₀ x).symm) (fun x => he x.val x.property)

variable [Algebra R T] (ρ : D →ₐ[R] T)

local notation "t" => Spec.algebraMap R D
local notation "l" => Spec.algebraMap R T
local notation "bb" => Spec.map (CommRingCat.ofHom ρ.toRingHom)
local notation "FT" => cartesianStableFamily F l

private theorem markedAlong (f : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (U : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (a : cartesianStableFamily F f ≅ U) (r : R) :
    ((forward a).comp (pull F f)) (algebraMap R (ringOf F) r) =
      algebraMap T (ringOf U) (algebraMap R T r) := by
  subst f
  rw [RingHom.comp_apply]
  exact actualStableMarkedPowerPullback_algebraMap F (algebraMap R T) a r

@[elab_without_expected_type]
private theorem compareScalar (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (a : FT ≅ cartesianStableFamily G bb) (r : R) :
    ((forward a).comp (pull F l)) (algebraMap R (ringOf F) r) =
      pull G bb (algebraMap D (ringOf G) (algebraMap R D r)) := by
  have he : algebraMap R T r = ρ.toRingHom (algebraMap R D r) := (ρ.commutes r).symm
  rw [markedAlong F l rfl _ a r, pull_algebraMap G ρ.toRingHom, he]

variable (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
local notation "Z" => cartesianStableFamily H t
local notation "K" => cartesianStableFamily Z bb
local notation "HT" => cartesianStableFamily H l
local notation "ee" => cartesianStableFamilyDirectToIterated H t bb l (actualSpecMap_algHom_over ρ)

private theorem cancelCharts {S A B X Y U V : Scheme.{0}}
    (a : S ≅ A) (b : X ≅ B) (c : U ≅ V)
    (f : A ⟶ B) (g : A ⟶ Y) (k : Y ⟶ V) (p : X ⟶ U)
    (h : (a.hom ≫ f ≫ b.inv) ≫ p = a.hom ≫ g ≫ k ≫ c.inv) :
    f ≫ b.inv ≫ p ≫ c.hom = g ≫ k := by
  have he := congrArg (fun z => a.inv ≫ z ≫ c.hom) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using he

/-- A recorded degree identifies the reconstructed curve map on the iterated pullback. -/
theorem actualStablePowerChartFormula_onTest
    (a : FT ≅ HT) (hd : 0 < d) (s : I → piece F d) (v : piece F d → piece Z d)
    (p : Proj (piece Z) ⟶ Proj (piece F))
    (h : actualPowerChartFormula hd (algebraMap R D) s v p)
    (hc : ∀ x : Proj (piece F), ∃ i, x ∈ Proj.basicOpen (piece F) (s i).val)
    (gen : ∀ i, actualPowerRatioGenerates (s i).property)
    (hv : actualStablePowerImageRecords F H ρ a v)
    (hF : pos F (C F)) (hZ : pos Z (C Z)) (hFT : pos FT (C FT)) (hK : pos K (C K)) :
    pullback.fst (Z).prestable.projection bb ≫ (recn Z (C Z) hZ).inv ≫
        p ≫ (recn F (C F) hF).hom =
      (a ≪≫ ee).inv.iso.hom ≫ pullback.fst F.prestable.projection l := by
  obtain ⟨α, ha, hq⟩ :=
    exists_actualStablePowerMarkedRingHomCharts F l K (a ≪≫ ee) hF hFT hK
  obtain ⟨β, hb, hr⟩ := exists_actualStablePowerProjectionRingHomCharts Z bb hZ hK
  have hs := specializePair F Z K hd s v p h hc gen α β _ _ hq hr _ _ ha hb
    (compareScalar F ρ Z (a ≪≫ ee)) hv
  exact cancelCharts _ _ _ _ _ _ _ hs

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem restrictionOnIterated
    {A B V : Scheme.{0}} (G : StableMarkedCurveFamily A g n)
    (i : B ⟶ A) (k : V ⟶ B) (j : V ⟶ A) (h : k ≫ i = j) :
    (cartesianStableFamilyDirectToIterated G i k j h).inv.iso.hom ≫
      markedCartesianRestriction G.prestable.projection i k j h =
      pullback.fst (pullback.snd G.prestable.projection i) k := by
  apply pullback.hom_ext
  · rw [Category.assoc, markedCartesianRestriction_fst]
    exact cartesianStableFamilyDirectToIterated_inv_fst G i k j h
  · have he := (cartesianStableFamilyDirectToIterated G i k j h).inv.hom_over
    change (cartesianStableFamilyDirectToIterated G i k j h).inv.iso.hom ≫
      pullback.snd G.prestable.projection j =
      pullback.snd (pullback.snd G.prestable.projection i) k at he
    rw [Category.assoc, markedCartesianRestriction, pullback.lift_snd, ← Category.assoc,
      he, pullback.condition]

private theorem projectTest {U V W X Y : Scheme.{0}} (e : U ≅ V)
    (f : V ⟶ W) (g : W ⟶ X) (k : V ⟶ Y) (br : U ⟶ Y) (p : Y ⟶ X)
    (he : e.hom ≫ k = br) (h : br ≫ p = (e.hom ≫ f) ≫ g) :
    f ≫ g = k ≫ p := by
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← Category.assoc, he, h]

/-- Recover the first projection of the original marked inverse on every affine test. -/
theorem actualStablePowerChartFormula_recovers
    (a : FT ≅ HT) (hd : 0 < d) (s : I → piece F d) (v : piece F d → piece Z d)
    (p : Proj (piece Z) ⟶ Proj (piece F))
    (h : actualPowerChartFormula hd (algebraMap R D) s v p)
    (hc : ∀ x : Proj (piece F), ∃ i, x ∈ Proj.basicOpen (piece F) (s i).val)
    (gen : ∀ i, actualPowerRatioGenerates (s i).property)
    (hv : actualStablePowerImageRecords F H ρ a v)
    (hF : pos F (C F)) (hZ : pos Z (C Z)) :
    a.inv.iso.hom ≫ pullback.fst F.prestable.projection l =
      markedCartesianRestriction H.prestable.projection t bb l (actualSpecMap_algHom_over ρ) ≫
        (recn Z (C Z) hZ).inv ≫ p ≫ (recn F (C F) hF).hom := by
  let hFT := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    F (C F) l (C FT) hF
  let hK := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    Z (C Z) bb (C K) hZ
  have hs := actualStablePowerChartFormula_onTest F ρ H a hd s v p h hc gen hv hF hZ hFT hK
  exact projectTest (ee).inv.iso a.inv.iso.hom _ _ _ _
    (restrictionOnIterated H t bb l (actualSpecMap_algHom_over ρ)) hs

end WP.AlgebraicGeometry.MarkedCurves
