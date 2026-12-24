import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingIsomorphism

/-! Evaluation of a homogeneous comparison in two chosen frames on one open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {X : Scheme.{0}} {N : X.Modules} {ι κ : Type}

abbrev Atlas (M : X.Modules) (O : ι → X.Opens) :=
  ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i))

variable (O : ι → X.Opens) (I : Atlas N O)
    (P : κ → X.Opens) (J : Atlas N P)

abbrev frameCoeff (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O I i j

abbrev value {U : ι → X.Opens} {v : ∀ i j, Γ(X, U i ⊓ U j)} {d : ℕ}
    (a : actualZariskiLinePowerSections U v d) (i : ι) {W : X.Opens}
    (hi : W ≤ U i) : Γ(X, W) :=
  X.presheaf.map (homOfLE (le_inf le_top hi)).op (a.val i)

private def unionFrame : Atlas N (Sum.elim O P) :=
  fun k => match k with
    | .inl i => I i
    | .inr j => (SheafOfModules.overFunctor _ _).mapIso (Iso.refl N) ≪≫ J j

theorem overlap (hO : iSup O = ⊤) (hP : iSup P = ⊤) {d : ℕ}
    (x : actualZariskiLinePowerSections O (frameCoeff O I) d)
    (i : ι) (j : κ) {W : X.Opens} (hi : W ≤ O i) (hj : W ≤ P j) :
    value x i hi =
      (actualOpenFrameSections (I i) hi ((actualOpenFrameSections (J j) hj).symm 1)) ^ d *
        value (actualRankOnePowerSections_isoOfSheafIso O I P J (Iso.refl N) hO hP d x) j hj := by
  let s := (actualOpenFrameSections (J j) hj).symm 1
  have ht := actualOpenFrameTransition_sections (Sum.elim O P) (unionFrame O I P J)
    (i := Sum.inl i) (j := Sum.inr j) hi hj s
  have h : actualOpenFrameSections (unionFrame O I P J (Sum.inr j)) hj s = 1 :=
    (actualOpenFrameSections (J j) hj).apply_symm_apply 1
  rw [h, mul_one] at ht
  change value x i hi = (actualOpenFrameSections (I i) hi s) ^ d * _
  change actualOpenFrameSections (I i) hi s = _ at ht
  rw [ht]
  exact actualRankOnePowerSections_isoOfSheafIso_overlap O I P J (Iso.refl N) hO hP x i j hi hj

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
