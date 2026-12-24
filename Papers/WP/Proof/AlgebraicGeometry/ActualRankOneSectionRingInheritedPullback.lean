import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingPullbackSubcover

/-! Exact coherence of original rank-one section-ring pullback in the
actual inherited frames, independent of the original covering charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
  {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N) (hO : iSup O = ⊤)

private abbrev coeff {Z : Scheme.{0}} {J : Type} {L : Z.Modules} (A : J → Z.Opens)
    (B : ∀ i, L.over (A i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (A i)))
    (i j : J) : Γ(Z, A i ⊓ A j) := actualOpenFrameTransition A B i j

private abbrev sourceRing := actualZariskiLineSectionRing O (coeff O F)
private abbrev preimages (i : ι) := f ⁻¹ᵁ O i

private theorem preimageCover (h : iSup O = ⊤) : iSup (preimages O f) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show f y ∈ iSup O from h ▸ Opens.mem_top (f y))
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

private abbrev pullbackCoefficients {Z W : Scheme.{0}} {J : Type} (A : J → W.Opens)
    (k : Z ⟶ W) (v : ∀ i j, Γ(W, A i ⊓ A j)) :=
  actualZariskiGluedLine_restrictTransition A v k

private abbrev compositeIdentification {Z : Scheme.{0}} {L : Z.Modules}
    (g : Z ⟶ Y) (c : (Scheme.Modules.pullback g).obj N ≅ L) :=
  ((Scheme.Modules.pullbackComp g f).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso b ≪≫ c

/-- Equal original transition families give the same actual homogeneous ring. -/
def actualZariskiLineSectionRing_congrTransition {Z : Scheme.{0}} {J : Type} {A : J → Z.Opens}
    {u v : ∀ i j, Γ(Z, A i ⊓ A j)} (h : u = v) :
    actualZariskiLineSectionRing A u ≃+* actualZariskiLineSectionRing A v := by
  subst v
  exact RingEquiv.refl _

private abbrev ringCongr := @actualZariskiLineSectionRing_congrTransition

private theorem pullback_cast_comp {J : Type} (A : J → X.Opens)
    (u : ∀ i j, Γ(X, A i ⊓ A j)) {Z : Scheme.{0}} (g : Z ⟶ Y)
    {v : ∀ i j, Γ(Y, f ⁻¹ᵁ A i ⊓ f ⁻¹ᵁ A j)}
    {w w' : ∀ i j, Γ(Z, (g ≫ f) ⁻¹ᵁ A i ⊓ (g ≫ f) ⁻¹ᵁ A j)}
    (h : pullbackCoefficients A f u = v)
    (k : pullbackCoefficients (preimages A f) g v = w)
    (l : w = w') (h₀ : pullbackCoefficients A (g ≫ f) u = w') :
    (ringCongr l).toRingHom.comp
      (((ringCongr k).toRingHom.comp
        (actualZariskiLineSectionRing_pullback (preimages A f) v g)).comp
          ((ringCongr h).toRingHom.comp (actualZariskiLineSectionRing_pullback A u f))) =
    (ringCongr h₀).toRingHom.comp (actualZariskiLineSectionRing_pullback A u (g ≫ f)) := by
  subst v w w'
  exact actualZariskiLineSectionRing_pullback_comp A u f g

/-- Pull back the actual homogeneous sections in the canonical
inherited frames of the specified genuine module inverse image. -/
def actualRankOneSectionRing_pullbackInFrames :
    sourceRing O F →+*
      actualZariskiLineSectionRing (preimages O f)
        (coeff (preimages O f) (actualRankOneFrame_pullback O F f b hO)) :=
  (ringCongr (actualRankOneFrame_pullback_transition O F f b hO).symm).toRingHom.comp
    (actualZariskiLineSectionRing_pullback O (coeff O F) f)

section IteratedSections

variable {Z : Scheme.{0}} {L : Z.Modules}
  (g : Z ⟶ Y) (c : (Scheme.Modules.pullback g).obj N ≅ L)

private theorem iteratedFrameCoefficients :
    coeff (preimages O (g ≫ f))
      (actualRankOneFrame_pullback (preimages O f) (actualRankOneFrame_pullback O F f b hO)
        g c (preimageCover O f hO)) =
    coeff (preimages O (g ≫ f))
      (actualRankOneFrame_pullback O F (g ≫ f) (compositeIdentification f b g c) hO) :=
  congrArg (coeff (preimages O (g ≫ f)))
    (funext (actualRankOneFrame_pullback_comp O F f b hO g c))

set_option maxHeartbeats 550000 in
-- Both iterations are compared in the same literal pulled-back coefficient rings.
/-- The actual inherited-frame section pullback composes along arbitrary
scheme maps, using the exact inverse-image comparison on its line module. -/
theorem actualRankOneSectionRing_pullbackInFrames_comp :
    (ringCongr (iteratedFrameCoefficients O F f b hO g c)).toRingHom.comp
        ((actualRankOneSectionRing_pullbackInFrames (preimages O f)
          (actualRankOneFrame_pullback O F f b hO) g c (preimageCover O f hO)).comp
            (actualRankOneSectionRing_pullbackInFrames O F f b hO)) =
      actualRankOneSectionRing_pullbackInFrames O F (g ≫ f)
        (compositeIdentification f b g c) hO := by
  let A := preimages O f
  let B := preimages O (g ≫ f)
  let E := actualRankOneFrame_pullback O F f b hO
  let E₂ := actualRankOneFrame_pullback A E g c (preimageCover O f hO)
  let E₀ := actualRankOneFrame_pullback O F (g ≫ f) (compositeIdentification f b g c) hO
  let h := (actualRankOneFrame_pullback_transition O F f b hO).symm
  let k := (actualRankOneFrame_pullback_transition A E g c (preimageCover O f hO)).symm
  let l := iteratedFrameCoefficients O F f b hO g c
  let h₀ := (actualRankOneFrame_pullback_transition O F (g ≫ f)
    (compositeIdentification f b g c) hO).symm
  unfold actualRankOneSectionRing_pullbackInFrames
  exact @pullback_cast_comp X Y f ι O (coeff O F) Z g (coeff A E) (coeff B E₂) (coeff B E₀)
    h k l h₀

end IteratedSections

end WP.AlgebraicGeometry
