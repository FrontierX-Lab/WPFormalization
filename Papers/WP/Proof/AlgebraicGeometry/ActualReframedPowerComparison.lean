import Papers.WP.Proof.AlgebraicGeometry.ActualInheritedPowerComponent

/-! Read an equality over the structure sheaf in the two inherited frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {X : Scheme.{0}} {N : X.Modules} {ι κ : Type} {d : ℕ}

variable (O : ι → X.Opens) (I : Atlas N O)
    (P : κ → X.Opens) (J : Atlas N P)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)

abbrev powerAt := actualZariskiLinePowerSections O (frameCoeff O I)
abbrev ringAt := actualZariskiLineSectionRing O (frameCoeff O I)
abbrev scalar := actualZariskiLineSectionRing_structureMap O (frameCoeff O I)
abbrev reframe := actualRankOneSectionRing_isoOfSheafIso O I P J (Iso.refl N) hO hP

theorem reframe_id (x : ringAt O I) : reframe O I O I hO hO x = x := by
  apply (reframe O I O I hO hO).injective
  have he := actualRankOneSectionRing_isoOfSheafIso_comp O I O I (Iso.refl N)
    O I (Iso.refl N) hO hO hO
  rw [Iso.refl_trans] at he
  exact DFunLike.congr_fun he x

private theorem value_smul (x : powerAt O I d) (r : Γ(X, ⊤))
    (i : ι) (hi : ⊤ ≤ O i) : value (r • x) i hi = r * value x i hi := by
  let k : (⊤ : X.Opens) ⊓ O i ≤ ⊤ := inf_le_left
  let l : (⊤ : X.Opens) ≤ ⊤ ⊓ O i := le_inf le_top hi
  change (X.presheaf.map (homOfLE l).op).hom
      ((X.presheaf.map (homOfLE k).op).hom r * x.val i) = _
  rw [map_mul]
  have ht : X.presheaf.map (homOfLE l).op (X.presheaf.map (homOfLE k).op r) = r := by
    rw [← X.presheaf.map_comp_apply]
    change X.presheaf.map (𝟙 (op ⊤)) r = _
    rw [X.presheaf.map_id]
    rfl
  exact congrArg (· * value x i hi) ht

theorem value_comparison (x : powerAt O I d) (y : powerAt P J d) (r : Γ(X, ⊤))
    (he : reframe O I P J hO hP (component x) = scalar P J r * component y)
    (i : ι) (j : κ) (hi : ⊤ ≤ O i) (hj : ⊤ ≤ P j) :
    value x i hi =
      (actualOpenFrameSections (I i) hi ((actualOpenFrameSections (J j) hj).symm 1)) ^ d *
        (r * value y j hj) := by
  have h : component (actualRankOnePowerSections_isoOfSheafIso O I P J (Iso.refl N)
      hO hP d x) = component (r • y) :=
    (actualRankOneSectionRing_isoOfSheafIso_of O I P J (Iso.refl N) hO hP d x).symm.trans
      (he.trans (actualZariskiLineSectionRing_structureMap_mul_of P (frameCoeff P J) r d y))
  have h' := DirectSum.of_injective (β := powerAt P J) d h
  rw [overlap O I P J hO hP x i j hi hj, h', value_smul]

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
