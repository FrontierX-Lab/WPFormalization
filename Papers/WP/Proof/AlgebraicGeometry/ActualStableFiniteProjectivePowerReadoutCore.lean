import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerIdempotent
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveColumnKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback

/-! Projective columns in the original graded readout and their transport. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

section SectionMap

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (d : ℕ) {A V : Type} [CommRing A] [Algebra R A] [AddCommGroup V] [Module R V]
    (e : actualAffineSectionRing q O u ≃ₐ[R] A)
    (a : V ≃ₗ[R] actualAffinePowerSections q O u d)

private def readSection : V →ₗ[R] A :=
  (e.toLinearMap.comp (actualAffineSectionRing_gradeInclusion q O u d)).comp a.toLinearMap

private theorem readSection_of_equiv_eq (x : V) (y : actualAffinePowerSections q O u d)
    (h : a x = y) :
    e (actualAffineSectionRing_gradeInclusion q O u d y) = readSection q O u d e a x := by
  subst y
  rfl

private theorem readSection_injective : Function.Injective (readSection q O u d e a) := by
  have hi : Function.Injective (actualAffineSectionRing_gradeInclusion q O u d) :=
    DirectSum.of_injective (β := fun n => (actualAffinePowerSections q O u n : Type)) d
  exact e.injective.comp (hi.comp a.injective)

private theorem readSection_range (P : Submodule R A)
    (hp : ∀ x, e x ∈ P ↔ x ∈ actualAffineSectionRing_grade q O u d) :
    (readSection q O u d e a).range = P := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [hp, actualAffineSectionRing_grade_eq_range]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨a z, e.injective hz⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := a.surjective z
    exact ⟨w, rfl⟩

end SectionMap

section FrameComparison

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules} {ι κ : Type}
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of T)} {f : Y ⟶ X}
    (H : IsPullback f p q (Spec.algebraMap R T))
    (O : ι → X.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev frameTransition (i j : ι) : Γ(X, O i ⊓ O j) :=
  actualOpenFrameTransition O F i j

private abbrev pullbackOpens (i : ι) := f ⁻¹ᵁ O i

private abbrev pullbackTransition :=
  actualZariskiGluedLine_restrictTransition O (frameTransition O F) f

private theorem frameTensor_one (d : ℕ)
    (x : actualAffinePowerSections q O (frameTransition O F) d) :
    let L := actualZariskiGluedLine O (fun i j => frameTransition O F i j ^ d)
    let L' := actualZariskiGluedLine (pullbackOpens (f := f) O)
      (fun i j => pullbackTransition (f := f) O F i j ^ d)
    let e := actualZariskiLinePower_pullbackIso O F f hO d
    actualGroundPullbackSectionTensor q p f H.w L L' e.hom ⊤ (1 ⊗ₜ[R] x) =
      actualZariskiLinePowerSections_pullback O (frameTransition O F) f d x := by
  dsimp only
  rw [actualGroundPullbackSectionTensor_tmul, one_smul]
  apply Subtype.ext
  funext i
  exact actualZariskiLinePower_pullbackIso_adjoint_coefficient O F f hO d x i

omit [Algebra R T] in
include hO in
private theorem frameRing_pullbackPower
    (P : κ → Y.Opens) (hP : iSup P = ⊤)
    (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
    (e : (Scheme.Modules.pullback f).obj M ≅ N) (d : ℕ)
    (x : actualAffinePowerSections q O (frameTransition O F) d) :
    let ζ : actualAffineSectionRing p (pullbackOpens (f := f) O)
        (pullbackTransition (f := f) O F) ≃ₐ[T]
          actualAffineSectionRing p P (frameTransition P G) :=
      actualRankOneSectionRing_groundReframePullback O F P G p f e hO hP
    let i := actualAffineSectionRing_gradeInclusion p (pullbackOpens (f := f) O)
      (pullbackTransition (f := f) O F) d
    actualRankOneSectionRing_groundPullbackToFrames O F P G q p f e hO hP
        (actualAffineSectionRing_gradeInclusion q O (frameTransition O F) d x) =
      ζ (i (actualZariskiLinePowerSections_pullback O (frameTransition O F) f d x)) := by
  let ζ : actualAffineSectionRing p (pullbackOpens (f := f) O)
      (pullbackTransition (f := f) O F) ≃ₐ[T]
      actualAffineSectionRing p P (frameTransition P G) :=
    actualRankOneSectionRing_groundReframePullback O F P G p f e hO hP
  let z := actualAffineSectionRing_gradeInclusion q O (frameTransition O F) d x
  have h : actualRankOneSectionRing_groundPullbackToFrames O F P G q p f e hO hP z =
      ζ (actualZariskiLineSectionRing_pullback O (frameTransition O F) f z) :=
    DFunLike.congr_fun
      (actualRankOneSectionRing_pullbackToFrames_eq_reframePullback O F f e hO P G hP) z
  exact h.trans (congrArg ζ
    (actualZariskiLineSectionRing_pullback_of O (frameTransition O F) f d x))

end FrameComparison

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase

private abbrev opensOf (i : Fin (C F).size) := ((C F).opens i).val
private abbrev coeff (i j : Fin (C F).size) : Γ(F.prestable.curve, opensOf F i ⊓ opensOf F j) :=
  actualOpenFrameTransition (opensOf F) (C F).frame i j
private abbrev q := F.prestable.projection
private abbrev M (d : ℕ) := actualZariskiGluedLine (opensOf F) (fun i j => coeff F i j ^ d)
private abbrev V (d : ℕ) := actualAffinePowerSections (q F) (opensOf F) (coeff F) d

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
-- The comparison identifies the pulled frames and their tensor coefficient maps.
/-- Projective universal sections in the canonical frames give columns whose
idempotent relations hold on every affine base change of the original family. -/
theorem exists_actualStablePowerIdempotent_of_canonicalUniversalSections
    (d : ℕ) [Module.Finite R (V F d)] [Module.Projective R (V F d)]
    (univ : ∀ (T : Type) [CommRing T] [Algebra R T] (Y : Scheme.{0})
      (f : Y ⟶ F.prestable.curve) (p : Y ⟶ Spec (CommRingCat.of T))
      (H : IsPullback f p (q F) (Spec.algebraMap R T))
      (N : Y.Modules) (e : (Scheme.Modules.pullback f).obj (M F d) ≅ N),
      Function.Bijective (actualGroundPullbackSectionTensor (q F) p f H.w (M F d) N e.hom ⊤)) :
    ∃ r u E, ActualStablePowerIdempotent F d r u E := by
  obtain ⟨r, w, E, hE, hw, hT⟩ := exists_actualFiniteProjectivePowerCoordinates R (V F d)
  let O := opensOf F
  let u := coeff F
  let A := C F
  let j : V F d →ₗ[R] ringOf F := actualAffineSectionRing_gradeInclusion (q F) O u d
  let a (i : Fin r) := j (w i)
  have hj : j.range = grade F A d := (actualAffineSectionRing_grade_eq_range (q F) O u d).symm
  have hinj : Function.Injective j :=
    DirectSum.of_injective (β := fun k => (actualAffinePowerSections (q F) O u k : Type)) d
  obtain ⟨ha, hspan, _⟩ :=
    actualFiniteProjectivePowerCoordinates_image j hinj _ hj w hw a (fun _ => rfl)
  refine ⟨r, a, E, hE, ha, hspan, ?_⟩
  intro T _ _
  let b := Spec.algebraMap R T
  let G := cartesianStableFamily F b
  let B := C G
  let f : G.prestable.curve ⟶ F.prestable.curve := pullback.fst (q F) b
  let p := q G
  let H : IsPullback f p (q F) b := IsPullback.of_hasPullback (q F) b
  let P := fun i => f ⁻¹ᵁ O i
  let v := actualZariskiGluedLine_restrictTransition O u f
  let N := actualZariskiGluedLine P (fun i j => v i j ^ d)
  let e := actualZariskiLinePower_pullbackIso O A.frame f A.covers d
  let sectionTensor := actualGroundPullbackSectionTensor (q F) p f H.w (M F d) N e.hom ⊤
  have hTensor := univ T _ f p H N e
  let c : (T ⊗[R] V F d) ≃ₗ[T] actualAffinePowerSections p P v d :=
    LinearEquiv.ofBijective sectionTensor hTensor
  let lineMap := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b
  let ι : actualAffineSectionRing p P v ≃ₐ[T] ringOf G :=
    actualRankOneSectionRing_groundReframePullback O A.frame (opensOf G) B.frame p f
      lineMap A.covers B.covers
  let g' : (T ⊗[R] V F d) →ₗ[T] ringOf G := readSection p P v d ι c
  have hg : g'.range = grade G B d :=
    readSection_range p P v d ι c _ (actualRankOneSectionRing_groundReframePullback_mem_grade
      O A.frame (opensOf G) B.frame p f lineMap A.covers B.covers d)
  let k : ringOf F →+* ringOf G :=
    actualRankOneSectionRing_groundPullbackToFrames O A.frame (opensOf G) B.frame
      (q F) p f lineMap A.covers B.covers
  have hpull : pull F b = k := rfl
  have hx (i : Fin r) : pull F b (a i) = g' (1 ⊗ₜ[R] w i) := by
    let t := actualZariskiLinePowerSections_pullback O u f d (w i)
    have ht : c (1 ⊗ₜ[R] w i) = t := frameTensor_one H O A.covers A.frame d (w i)
    have h₁ : k (a i) = ι (actualAffineSectionRing_gradeInclusion p P v d t) :=
      frameRing_pullbackPower (q := q F) (p := p) (f := f) O A.covers A.frame
        (opensOf G) B.covers B.frame lineMap d (w i)
    have h₂ : ι (actualAffineSectionRing_gradeInclusion p P v d t) = g' (1 ⊗ₜ[R] w i) :=
      readSection_of_equiv_eq p P v d ι c (1 ⊗ₜ[R] w i) t ht
    rw [hpull]
    exact h₁.trans h₂
  let wT (i : Fin r) : T ⊗[R] V F d := 1 ⊗ₜ[R] w i
  let aT (i : Fin r) : ringOf G := pull F b (a i)
  let ET := E.map (algebraMap R T)
  have hwT : Submodule.span T (Set.range wT) = ⊤ := (hT T).1
  have hET (t : Fin r → T) : (∑ i, t i • wT i) = 0 ↔ ET.mulVec t = 0 := (hT T).2 t
  have hg' : Function.Injective g' := readSection_injective p P v d ι c
  have hwEq (i : Fin r) : aT i = g' (wT i) := hx i
  have comparison := actualFiniteProjectivePowerCoordinates_image_kernel
    (S := T) (W := T ⊗[R] V F d) (A := ringOf G) (r := r)
    g' hg' (grade G B d) hg wT hwT aT (fun i => hwEq i) ET (fun t => hET t)
  constructor
  · exact comparison.1
  · intro t
    exact comparison.2 t

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

end
