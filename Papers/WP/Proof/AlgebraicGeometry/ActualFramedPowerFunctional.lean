import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineDualVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedPowerOverlapValue

/-! Contraction with the tensor power of a linear form in a chosen line atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PositiveTest

open ValuedPower

variable {X : Scheme.{0}} {N : X.Modules} {ι : Type} (O : ι → X.Opens) (I : Atlas N O)

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

variable (φ : N ⟶ unit X)

abbrev dualCoeff (i : ι) : Γ(X, O i) :=
  actualSingleFrameMorphismCoefficient (O i) (I i) (Iso.refl _) φ

private theorem eval (i : ι) {W : X.Opens} (hi : W ≤ O i) (s : Γ(N, W)) :
    Scheme.Modules.Hom.app φ W s =
      actualOpenFrameSections (I i) hi s * res hi (dualCoeff O I φ i) := by
  let ψ := (I i).inv ≫ φ.over (O i) ≫ (Iso.refl _).hom
  have h := actualOpenUnitMap_value ψ hi (actualOpenFrameSections (I i) hi s)
  change Scheme.Modules.Hom.app φ W ((actualOpenFrameSections (I i) hi).symm
    (actualOpenFrameSections (I i) hi s)) = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

private theorem changeFrame (i j : ι) {W : X.Opens} (hi : W ≤ O i) (hj : W ≤ O j) :
    res hj (dualCoeff O I φ j) =
      res (le_inf hi hj) (frameCoeff O I i j) * res hi (dualCoeff O I φ i) := by
  let s := (actualOpenFrameSections (I j) hj).symm 1
  have ht := actualOpenFrameTransition_sections O I hi hj s
  have hj' : actualOpenFrameSections (I j) hj s = 1 :=
    (actualOpenFrameSections (I j) hj).apply_symm_apply 1
  have h := (eval O I φ j hj s).symm.trans (eval O I φ i hi s)
  rw [ht, hj', mul_one, one_mul] at h
  exact h

private theorem res_res {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (a : Γ(X, U)) :
    res k (res h a) = res (k.trans h) a := by
  change (X.presheaf.map (homOfLE k).op) ((X.presheaf.map (homOfLE h).op) a) =
    (X.presheaf.map (homOfLE (k.trans h)).op) a
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private abbrev overlap (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private abbrev window (i : ι) := (⊤ : X.Opens) ⊓ O i

private abbrev resLeft (i j : ι) : Γ(X, window O i) →+* Γ(X, overlap O i j) :=
  res (inf_le_inf_left _ inf_le_left)

private abbrev resRight (i j : ι) : Γ(X, window O j) →+* Γ(X, overlap O i j) :=
  res (inf_le_inf_left _ inf_le_right)


/-- Evaluating an arbitrary homogeneous section against a linear form gives a
single global scalar with the prescribed coefficient on every original open. -/
theorem contract (hO : iSup O = ⊤) {d : ℕ}
    (z : actualZariskiLinePowerSections O (frameCoeff O I) d) :
    ∃ a : Γ(X, ⊤), ∀ i, res (inf_le_left : window O i ≤ ⊤) a =
      z.val i * (res inf_le_right (dualCoeff O I φ i)) ^ d := by
  let u := frameCoeff O I
  let w (i : ι) := z.val i * (res inf_le_right (dualCoeff O I φ i)) ^ d
  have hw : ∀ i j, resLeft O i j (w i) =
      res (inf_le_right : overlap O i j ≤ O i ⊓ O j) (u i j ^ 0) * resRight O i j (w j) := by
    intro i j
    let hi : overlap O i j ≤ O i := inf_le_right.trans inf_le_left
    let hj : overlap O i j ≤ O j := inf_le_right.trans inf_le_right
    have h := z.property i j
    change resLeft O i j (z.val i) =
      res (inf_le_right : overlap O i j ≤ O i ⊓ O j) (u i j ^ d) *
        resRight O i j (z.val j) at h
    rw [pow_zero, map_one, one_mul]
    unfold w
    rw [map_mul, map_mul (resRight O i j), h]
    simp only [resLeft, resRight, map_pow, res_res]
    rw [changeFrame O I φ i j hi hj, mul_pow]
    change (_ * _) * _ = _ * (_ * _)
    ring
  let t : actualZariskiLinePowerSections O u 0 := ⟨w, hw⟩
  obtain ⟨a, ha⟩ := (actualZariskiLineSectionRing_degreeZeroIso O u hO).surjective t
  exact ⟨a, fun i => congrArg (fun b => b.val i) ha⟩

end WP.AlgebraicGeometry.MarkedCurves.PositiveTest
