import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRing

/-! On every actual open the original locally free rank-one module's
transition units give the genuine locally free powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {M : X.Modules} {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- The overlap of an original unit frame with itself has unit coefficient. -/
theorem actualOpenFrameTransition_diagonal (i : ι) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u O F i i) = 1 := by
  let a := (actualOpenFrameSections (F i) le_rfl).symm (1 : Γ(X, O i))
  have ha : actualOpenFrameSections (F i) le_rfl a = 1 :=
    (actualOpenFrameSections (F i) le_rfl).apply_symm_apply 1
  have h := actualOpenFrameTransition_sections O F (i := i) (j := i) le_rfl le_rfl a
  rw [ha, mul_one] at h
  exact h.symm

/-- The three actual frame comparisons compose on every common original
subopen, with their exact structure-sheaf coefficients. -/
theorem actualOpenFrameTransition_cocycle {V : X.Opens} (i j k : ι)
    (hi : V ≤ O i) (hj : V ≤ O j) (hk : V ≤ O k) :
    res (le_inf hi hj) (u O F i j) * res (le_inf hj hk) (u O F j k) =
      res (le_inf hi hk) (u O F i k) := by
  let a := (actualOpenFrameSections (F k) hk).symm (1 : Γ(X, V))
  have ha : actualOpenFrameSections (F k) hk a = 1 :=
    (actualOpenFrameSections (F k) hk).apply_symm_apply 1
  have hij := actualOpenFrameTransition_sections O F hi hj a
  have hjk := actualOpenFrameTransition_sections O F hj hk a
  have hik := actualOpenFrameTransition_sections O F hi hk a
  rw [ha, mul_one] at hjk hik
  exact (congrArg (res (le_inf hi hj) (u O F i j) * ·) hjk).symm.trans
    (hij.symm.trans hik)


private theorem powerDiagonal (d : ℕ) (i : ι) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u O F i i ^ d) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal O F i, one_pow]

private theorem powerCocycle (d : ℕ) (i j k : ι) :
    let T := O i ⊓ (O j ⊓ O k)
    res (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u O F i j ^ d) *
      res (show T ≤ O j ⊓ O k from inf_le_right) (u O F j k ^ d) =
      res (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u O F i k ^ d) := by
  let T := O i ⊓ (O j ⊓ O k)
  let hi : T ≤ O i := inf_le_left
  let hj : T ≤ O j := inf_le_right.trans inf_le_left
  let hk : T ≤ O k := inf_le_right.trans inf_le_right
  change res (le_inf hi hj) (u O F i j ^ d) * res (le_inf hj hk) (u O F j k ^ d) =
    res (le_inf hi hk) (u O F i k ^ d)
  rw [map_pow, map_pow, map_pow, ← mul_pow, actualOpenFrameTransition_cocycle O F i j k hi hj hk]

/-- Every actual power of the original rank-one module is locally
free, with the same original opens and genuine powered transitions. -/
theorem actualZariskiLinePower_locallyFree (cover : iSup O = ⊤) (d : ℕ) :
    (actualZariskiGluedLine O (fun i j => u O F i j ^ d)).IsLocallyFree :=
  actualZariskiGluedLine_locallyFree _ _ (powerDiagonal O F d) (powerCocycle O F d) cover

/-- The actual sheaf pullback of a power uses the pullbacks of the
original transition units on the genuine inverse image cover. -/
def actualZariskiLinePower_pullbackIso {Y : Scheme.{0}} (f : Y ⟶ X)
    (cover : iSup O = ⊤) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (actualZariskiGluedLine O (fun i j => u O F i j ^ d)) ≅
      actualZariskiGluedLine (fun i => f ⁻¹ᵁ O i)
        (fun i j => actualZariskiGluedLine_restrictTransition O (u O F) f i j ^ d) := by
  let e := actualZariskiGluedLine_pullbackIso O (fun i j => u O F i j ^ d)
    (powerDiagonal O F d) (powerCocycle O F d) f cover
  let v := actualZariskiGluedLine_restrictTransition O (fun i j => u O F i j ^ d) f
  have h : v = fun i j => actualZariskiGluedLine_restrictTransition O (u O F) f i j ^ d := by
    funext i j
    exact map_pow (f.app (O i ⊓ O j)).hom (u O F i j) d
  exact e ≪≫ eqToIso (congrArg (actualZariskiGluedLine (fun i => f ⁻¹ᵁ O i)) h)

private theorem coefficient_of_eqToHom {Y : Scheme.{0}} {P : ι → Y.Opens}
    {a b : ∀ i j, Γ(Y, P i ⊓ P j)} (h : a = b) (V : Y.Opens)
    (t : Γ(actualZariskiGluedLine P a, V)) (i : ι) :
    ((eqToHom (congrArg (actualZariskiGluedLine P) h)).val.app (op V) t).val i =
      t.val i := by
  cases h
  rfl

/-- On global section coordinates, the actual adjoint power pullback is
the original structure-sheaf pullback in every genuine affine frame. -/
theorem actualZariskiLinePower_pullbackIso_adjoint_coefficient {Y : Scheme.{0}}
    (f : Y ⟶ X) (cover : iSup O = ⊤) (d : ℕ)
    (s : actualZariskiLinePowerSections O (u O F) d) (i : ι) :
    let adj := Scheme.Modules.pullbackPushforwardAdjunction f
    ((adj.homEquiv _ _ (actualZariskiLinePower_pullbackIso O F f cover d).hom).val.app
        (op (⊤ : X.Opens)) s).val i =
      f.app ((⊤ : X.Opens) ⊓ O i) (s.val i) := by
  dsimp only [actualZariskiLinePower_pullbackIso, Iso.trans_hom, eqToIso.hom]
  rw [Adjunction.homEquiv_naturality_right]
  let P : ι → Y.Opens := fun i => f ⁻¹ᵁ O i
  let va := actualZariskiGluedLine_restrictTransition O (fun i j => u O F i j ^ d) f
  let vb := fun i j => actualZariskiGluedLine_restrictTransition O (u O F) f i j ^ d
  have hu : va = vb := by
    funext i j
    exact map_pow (f.app (O i ⊓ O j)).hom (u O F i j) d
  change ((eqToHom (congrArg (actualZariskiGluedLine P) hu)).val.app
    (op (f ⁻¹ᵁ (⊤ : X.Opens))) (_)).val i = _
  rw [coefficient_of_eqToHom hu]
  change (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    (actualZariskiGluedLine_pullbackHom O (fun i j => u O F i j ^ d) f)).val.app
      (op (⊤ : X.Opens)) s).val i = _
  rw [actualZariskiGluedLine_pullbackHom, Equiv.apply_symm_apply]
  rfl

end WP.AlgebraicGeometry
