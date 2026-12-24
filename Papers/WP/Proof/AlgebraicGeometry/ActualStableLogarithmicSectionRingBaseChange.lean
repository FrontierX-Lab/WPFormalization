import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingFamilyIso

/-! The actual flat scalar extension of the stable logarithmic section
algebra expressed in the independently chosen actual finite frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section RankOne

variable {K : Type} [CommRing K] {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
  {ι κ : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (P : κ → Y.Opens)
  (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
  (p : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)
  (b : (Scheme.Modules.pullback f).obj M ≅ N)
  (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev coeff {Z : Scheme.{0}} {J : Type} {L : Z.Modules} (A : J → Z.Opens)
    (B : ∀ i, L.over (A i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (A i)))
    (i j : J) : Γ(Z, A i ⊓ A j) := actualOpenFrameTransition A B i j

private abbrev O' (i : ι) := f ⁻¹ᵁ O i
private abbrev u' := actualZariskiGluedLine_restrictTransition O (coeff O F) f
private abbrev inherited := actualAffineSectionRing p (O' O f) (u' O F f)
private abbrev target := actualAffineSectionRing p P (coeff P G)

/-- Reframing the actual pullback coefficients respects the original
affine ground on the actual target scheme. -/
def actualRankOneSectionRing_groundReframePullback :
    inherited O F p f ≃ₐ[K] target P G p where
  __ := actualRankOneSectionRing_reframePullback O F P G f b hO hP
  commutes' a :=
    actualRankOneSectionRing_reframePullback_structureMap O F P G f b hO hP
      (affineGroundConstantsTop p a)

/-- The original degree is unchanged on the actual affine ground
by changing the inherited frames. -/
theorem actualRankOneSectionRing_groundReframePullback_mem_grade (d : ℕ)
    (x : inherited O F p f) :
    actualRankOneSectionRing_groundReframePullback O F P G p f b hO hP x ∈
        actualAffineSectionRing_grade p P (coeff P G) d ↔
      x ∈ actualAffineSectionRing_grade p (O' O f) (u' O F f) d :=
  actualRankOneSectionRing_reframePullback_mem_grade O F P G f b hO hP d x

variable {R : Type} [CommRing R] [Algebra R K] [Module.Flat R K]
  (q : X ⟶ Spec (CommRingCat.of R)) [QuasiCompact q] [IsSeparated q]
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))

private abbrev source := actualAffineSectionRing q O (coeff O F)

/-- The actual flat coefficient extension of every original power
section, followed by reframing in an arbitrary prescribed target atlas. -/
def actualRankOneSectionRing_flatBaseChangeIntoFrames :
    K ⊗[R] source O F q ≃ₐ[K] target P G p :=
  (actualRankOneSectionRingFlatBaseChangeEquiv H O F hO).trans
    (actualRankOneSectionRing_groundReframePullback O F P G p f b hO hP)

/-- The equivalence between actual frame atlases preserves and detects
every original degree of the actual flat scalar extension. -/
theorem actualRankOneSectionRing_flatBaseChangeIntoFrames_mem_grade (d : ℕ)
    (x : K ⊗[R] source O F q) :
    actualRankOneSectionRing_flatBaseChangeIntoFrames O F P G p f b hO hP q H x ∈
        actualAffineSectionRing_grade p P (coeff P G) d ↔
      x ∈ (actualAffineSectionRing_grade q O (coeff O F) d).baseChange K := by
  unfold actualRankOneSectionRing_flatBaseChangeIntoFrames
  rw [AlgEquiv.trans_apply, actualRankOneSectionRing_groundReframePullback_mem_grade]
  exact actualRankOneSectionRingFlatBaseChangeEquiv_mem_grade H O F hO d x

/-- The canonical flat comparison sends a pure tensor to the scalar
multiple of the genuine coordinate pullback after the target reframe. -/
theorem actualRankOneSectionRing_flatBaseChangeIntoFrames_tmul
    (k : K) (x : source O F q) :
    actualRankOneSectionRing_flatBaseChangeIntoFrames O F P G p f b hO hP q H (k ⊗ₜ[R] x) =
      k • actualRankOneSectionRing_groundReframePullback O F P G p f b hO hP
        (actualAffineSectionRing_pullback q O (coeff O F) p f H x) := by
  change actualRankOneSectionRing_groundReframePullback O F P G p f b hO hP
    (actualAffineSectionRing_tensorMap q O (coeff O F) p f H (k ⊗ₜ[R] x)) = _
  rw [actualAffineSectionRing_tensorMap_tmul, map_smul]

end RankOne

section Stable

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of K))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap R K))
private abbrev changed := cartesianStableFamily F (f (R := R) (K := K))
private abbrev C {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n) :=
  actualStableLogarithmicFiniteFrames E
private abbrev U {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n) (i : Fin (C E).size) :=
  ((C E).opens i).val

/-- Over the actual flat affine base change, the original stable
logarithmic section algebra is computed in the actual chosen new frames. -/
def actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange :
    K ⊗[R] actualStableLogarithmicFiniteFrameSectionAlgebra F ≃ₐ[K]
      actualStableLogarithmicFiniteFrameSectionAlgebra (changed (K := K) F) := by
  let q := F.prestable.projection
  let f₀ := f (R := R) (K := K)
  let E := changed (K := K) F
  let : IsProper q := F.prestable.proper
  exact actualRankOneSectionRing_flatBaseChangeIntoFrames (U F) (C F).frame (U E) (C E).frame
    E.prestable.projection (pullback.fst q f₀)
    (actualStableCanonicalLogarithmicLine_baseChangeIso F f₀) (C F).covers (C E).covers q
    (IsPullback.of_hasPullback q f₀)

/-- The stable logarithmic comparison evaluates every original power
in the same homogeneous degree in the chosen actual new frames. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange_mem_grade (d : ℕ)
    (x : K ⊗[R] actualStableLogarithmicFiniteFrameSectionAlgebra F) :
    actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange F x ∈
        actualStableLogarithmicFiniteFrameSectionAlgebra_grade (changed (K := K) F) d ↔
      x ∈ (actualStableLogarithmicFiniteFrameSectionAlgebra_grade F d).baseChange K := by
  let : IsProper F.prestable.projection := F.prestable.proper
  unfold actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange
  apply actualRankOneSectionRing_flatBaseChangeIntoFrames_mem_grade

end Stable

end WP.AlgebraicGeometry.MarkedCurves
