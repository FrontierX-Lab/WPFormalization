import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicQuotientLift
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectionLocalCoverChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteProjectionArbitraryLocal

/-! Universal scalar extension for the sections of sufficiently large
logarithmic powers, first on the finite projection and then by descent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev M (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)

private abbrev res {U V : (X F).Opens} (h : V ≤ U) := ((X F).presheaf.map (homOfLE h).op).hom

private theorem powerDiag (d : ℕ) (i : Fin A.size) :
    res F (show O F A i ≤ O F A i ⊓ O F A i from le_inf le_rfl le_rfl)
      (u F A i i ^ d) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal (O F A) A.frame i, one_pow]

private theorem powerCocycle (d : ℕ) (i j l : Fin A.size) :
    let W := O F A i ⊓ (O F A j ⊓ O F A l)
    res F (show W ≤ O F A i ⊓ O F A j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (u F A i j ^ d) * res F (show W ≤ O F A j ⊓ O F A l from inf_le_right)
        (u F A j l ^ d) =
      res F (show W ≤ O F A i ⊓ O F A l from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (u F A i l ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow,
    actualOpenFrameTransition_cocycle (O F A) A.frame i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Projection
variable [IsLocalRing R] [Algebra ℚ R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.algebraMap R (k (R := R))
private abbrev j := pullback.fst (q F) (r (R := R))
private abbrev restrictedPower (d : ℕ) :=
  actualZariskiGluedLine (fun i => j F ⁻¹ᵁ O F A i) (fun i l =>
    actualZariskiGluedLine_restrictTransition (O F A) (u F A) (j F) i l ^ d)

set_option maxHeartbeats 2000000 in
-- Keep the original powered frame isomorphism in both actual Cartesian squares.
/-- A uniform bound works for every sheaf isomorphic to the indicated
power and every affine change of the original local ground. -/
theorem exists_actualStableLogarithmicPower_universalSections_of_finiteProjection
    (hRange : 2 < 2 * g + n) {ρ : Polynomial ℚ →+* R}
    (f : X F ⟶ Line ℚ R ρ) [IsFinite f] (hf : f ≫ toBase ℚ R ρ = q F) :
    ∃ m : ℕ, ∀ d, m ≤ d → ∀ (L : (X F).Modules) [L.IsQuasicoherent],
      (L ≅ M F A d) →
      ∀ (B : Type) [CommRing B] [Algebra R B],
      ∀ (Y : Scheme.{0}) (v : Y ⟶ X F) (p : Y ⟶ Spec (CommRingCat.of B))
        (H : IsPullback v p (q F) (Spec.algebraMap R B)) (N : Y.Modules)
        (e : (Scheme.Modules.pullback v).obj L ≅ N),
        Module.Flat R (((affineGroundModuleSheafFunctor (q F)).obj L).obj.obj (op ⊤)) ∧
          Function.Bijective (actualGroundPullbackSectionTensor (q F) p v H.w L N e.hom ⊤) := by
  obtain ⟨m, hm⟩ := exists_actualStableLogarithmicClosedFibre_nativeH1_zero F A hRange
  refine ⟨m, ?_⟩
  intro d hd L inst e B _ _ Y v p H N eN
  let : Flat (f ≫ toBase ℚ R ρ) := by rw [hf]; exact F.prestable.flat
  let D (i : Fin A.size) := (SheafOfModules.overFunctor (X F).ringCatSheaf (O F A i)).mapIso e ≪≫
    actualZariskiGluedLine_overFrame (O F A) (fun a b => u F A a b ^ d)
      (powerDiag F A d) (powerCocycle F A d) i
  let p₀ := pullback.snd (q F) (r (R := R))
  have H₀ : IsPullback (j F) p₀ (f ≫ toBase ℚ R ρ) (r (R := R)) := by
    rw [hf]
    exact IsPullback.of_hasPullback _ _
  let Z := pullback (q F) (r (R := R))
  let := structureHasExt Z
  let e₀ : (Scheme.Modules.pullback (j F)).obj L ≅ restrictedPower F A d :=
    (Scheme.Modules.pullback (j F)).mapIso e ≪≫
      actualZariskiLinePower_pullbackIso (O F A) A.frame (j F) A.covers d
  revert H
  rw [← hf]
  intro H'
  exact actualFiniteRelativeProjectiveLine_framedModule_universalSections f L
    (O F A) D A.covers H₀ (restrictedPower F A d) e₀.hom (hm d hd) H'
    N eN.hom

end Projection

set_option maxHeartbeats 1000000 in
-- Use the actual pulled-back frames to identify the pulled-back power.
private theorem pullbackPower_quasicoherent (d : ℕ) {Y : Scheme.{0}} (a : Y ⟶ X F) :
    ((Scheme.Modules.pullback a).obj (M F A d)).IsQuasicoherent := by
  let V (i : Fin A.size) := a ⁻¹ᵁ O F A i
  let C := actualRankOneFrame_pullback (O F A) A.frame a (Iso.refl _) A.covers
  let t := actualZariskiGluedLine_restrictTransition (O F A) (u F A) a
  let P := actualZariskiGluedLine V (fun i j => t i j ^ d)
  have ht : (fun i j => (actualOpenFrameTransition V C i j).val) = t :=
    actualRankOneFrame_pullback_transition (O F A) A.frame a (Iso.refl _) A.covers
  have hf : P.IsLocallyFree := by
    unfold P
    rw [← ht]
    exact actualZariskiLinePower_locallyFree V C (a.iSup_preimage_eq_top A.covers) d
  let e := actualZariskiLinePower_pullbackIso (O F A) A.frame a A.covers d
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso e.symm
    (inferInstance : P.IsQuasicoherent)

section Rational

variable [Algebra ℚ R]

set_option maxHeartbeats 2300000 in
-- Use the canonical maps for both routes through the affine tensor square.
/-- A finite pencil after a faithfully flat local extension gives one
bound over the original family for every affine change of coefficients. -/
theorem exists_actualStableLogarithmicPower_universalSections_of_localCover
    (hRange : 2 < 2 * g + n) (hProj : ActualFiniteProjectionAfterLocalCover (q F)) :
    ∃ m : ℕ, ∀ d, m ≤ d → ∀ (K : Type) [CommRing K] [Algebra R K],
      ∀ (Y : Scheme.{0}) (a : Y ⟶ X F) (p : Y ⟶ Spec (CommRingCat.of K))
        (H : IsPullback a p (q F) (Spec.algebraMap R K)) (N : Y.Modules)
        (e : (Scheme.Modules.pullback a).obj (M F A d) ≅ N),
        Module.Flat R (((affineGroundModuleSheafFunctor (q F)).obj (M F A d)).obj.obj (op ⊤)) ∧
          Function.Bijective
            (actualGroundPullbackSectionTensor (q F) p a H.w (M F A d) N e.hom ⊤) := by
  obtain ⟨T, hT, b, hff, ρ, f, hfin, hf⟩ := hProj
  let : IsLocalRing T := hT
  let : IsFinite f := hfin
  let : Algebra R T := (Spec.preimage b).hom.toAlgebra
  let : Module.FaithfullyFlat R T := hff
  let : Algebra ℚ T := ((algebraMap R T).comp (algebraMap ℚ R)).toAlgebra
  let : IsProper (q F) := F.prestable.proper
  let G := cartesianStableFamily F b
  let D := actualStableLogarithmicFramesOfBaseChange F A b
  let q' := pullback.snd (q F) b
  let v := pullback.fst (q F) b
  have Hv : IsPullback v q' (q F) (Spec.algebraMap R T) := by
    rw [show Spec.algebraMap R T = b from Spec.map_preimage b]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨m, hm⟩ :=
    exists_actualStableLogarithmicPower_universalSections_of_finiteProjection G D hRange f hf
  refine ⟨m, ?_⟩
  intro d hd K _ _ Y a p H N e
  let B := K ⊗[R] T
  let c := Spec.algebraMap K B
  let r := Spec.algebraMap T B
  let L := M F A d
  let : L.IsLocallyFree := actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  let l := (Scheme.Modules.pullback v).obj L
  let : N.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso e (pullbackPower_quasicoherent F A d a)
  let : l.IsQuasicoherent := pullbackPower_quasicoherent F A d v
  let H₂ := IsPullback.of_hasPullback q' r
  have hsquare : IsPullback c r (Spec.algebraMap R K) (Spec.algebraMap R T) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K T)
  let u := pullback.fst q' r
  let p' := pullback.snd q' r
  have HP : IsPullback (u ≫ v) p' (q F) (c ≫ Spec.algebraMap R K) := by
    rw [hsquare.w]
    exact H₂.paste_horiz Hv
  have hw : (u ≫ v) ≫ q F = (p' ≫ c) ≫ Spec.algebraMap R K := by rw [HP.w, Category.assoc]
  let w := H.lift (u ≫ v) (p' ≫ c) hw
  have Hw : IsPullback w p' p c := HP.of_right' H
  have h : u ≫ v = w ≫ a := (H.lift_fst _ _ hw).symm
  let : QuasiCompact p := MorphismProperty.of_isPullback (P := @QuasiCompact) H inferInstance
  let : IsSeparated p := MorphismProperty.of_isPullback (P := @IsSeparated) H inferInstance
  have hs := hm d hd l (actualStableLogarithmicFramedPower_baseChangeIso F A b d)
    B (pullback q' r) u p' H₂
  constructor
  · let V := actualGroundPullbackTopSectionsTensorEquiv_of_flat Hv L l (𝟙 _)
    let : Module.Flat T (((affineGroundModuleSheafFunctor q').obj l).obj.obj (op ⊤)) :=
      (hs _ (Iso.refl _)).1
    apply (Module.Flat.iff_flat_tensorProduct R _ T).mp
    exact Module.Flat.of_linearEquiv V
  refine actualGroundPullbackTopSectionsTensor_bijective_of_faithfullyFlat_square
    H.w H₂.w Hv Hw h L N e ?_
  exact (hs _ _).2

end Rational

/-- For every stable type over an arbitrary local complex algebra, all
sufficiently high powers have flat global sections and commute with
every affine scalar extension through the canonical tensor map. -/
theorem exists_actualStableComplexLogarithmicPower_localUniversalSections
    [IsLocalRing R] [Algebra ℂ R] (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d, m ≤ d →
      Module.Flat R (((affineGroundModuleSheafFunctor (q F)).obj (M F A d)).obj.obj (op ⊤)) ∧
      ∀ (K : Type) [CommRing K] [Algebra R K] (Y : Scheme.{0}) (a : Y ⟶ X F)
        (p : Y ⟶ Spec (CommRingCat.of K)) (H : IsPullback a p (q F) (Spec.algebraMap R K))
        (N : Y.Modules) (e : (Scheme.Modules.pullback a).obj (M F A d) ≅ N),
        Function.Bijective
          (actualGroundPullbackSectionTensor (q F) p a H.w (M F A d) N e.hom ⊤) := by
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  obtain ⟨m, hm⟩ := exists_actualStableLogarithmicPower_universalSections_of_localCover
    F A hRange (actualStableFiniteProjectionAfterLocalCover F)
  refine ⟨m, ?_⟩
  intro d hd
  let j := Spec.algebraMap R R
  exact ⟨(hm d hd R _ _ _ (IsPullback.of_hasPullback (q F) j) _ (Iso.refl _)).1,
    fun K _ _ Y a p H N e => (hm d hd K Y a p H N e).2⟩

end WP.AlgebraicGeometry.MarkedCurves
