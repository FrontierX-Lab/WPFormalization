import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrderedCechComplex
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenResidueSectionLift

/-! The actual finite strictly increasing complex of two opens has its
original pair of chart terms and its literal overlap difference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace Opposite

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : TopCat.{0}}
  (F : TopCat.Sheaf (ModuleCat.{0} R) X) (U : Bool → Opens X)

/-- The two original opens in the order false, true. -/
def actualTwoOpenOrderedCover (i : Fin 2) : Opens X :=
  Fin.cases (U false) (fun _ => U true) i

private abbrev V := actualTwoOpenOrderedCover U
private abbrev C := actualFiniteOrderedCechComplex F (V U)
private abbrev openSections (W : Opens X) := F.obj.obj (op W)
private abbrev W {n : ℕ} (s : Fin (n + 1) → Fin 2) := ⨅ j, V U (s j)
private abbrev tuple (n : ℕ) := {s : Fin (n + 1) → Fin 2 // StrictMono s}

private def t₀ (i : Fin 2) : tuple 0 :=
  ⟨fun _ => i, fun a b h => (h.ne (Subsingleton.elim (α := Fin 1) a b)).elim⟩

private def t₁ : tuple 1 := ⟨id, strictMono_id⟩

private def degreeZeroIndex : Fin 2 ≃ tuple 0 where
  toFun := t₀
  invFun s := s.val 0
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    funext i
    fin_cases i
    rfl

private theorem degreeOneUnique (s : tuple 1) : s = t₁ := by
  have h : s.val 0 < s.val 1 := s.property (by decide)
  apply Subtype.ext
  funext i
  fin_cases i
  · exact Fin.ext (by change (s.val 0).val = 0; omega)
  · exact Fin.ext (by change (s.val 1).val = 1; omega)

private theorem W₀ (i : Fin 2) : W U (t₀ i).val = V U i :=
  le_antisymm (iInf_le _ (0 : Fin 1)) (le_iInf fun _ => le_rfl)

private theorem W₁ : W U t₁.val = U false ⊓ U true := by
  apply le_antisymm
  · exact le_inf (iInf_le _ (0 : Fin 2)) (iInf_le _ (1 : Fin 2))
  · apply le_iInf
    intro i
    fin_cases i
    · exact inf_le_left
    · exact inf_le_right

private abbrev WEquiv {A B : Opens X} (e : A = B) :
    openSections F A ≃ₗ[R] openSections F B :=
  (F.obj.mapIso (eqToIso e.symm).op).toLinearEquiv

/-- Degree-zero ordered Čech cochains are exactly pairs of the
two original section modules. -/
def actualTwoOpenOrderedCech_zeroEquiv :
    (C F U).X 0 ≃ₗ[R] (openSections F (U false) × openSections F (U true)) :=
  ((LinearEquiv.piCongrLeft R (fun s : tuple 0 => openSections F (W U s.val))
    degreeZeroIndex).symm.trans
    (LinearEquiv.piCongrRight (fun i => WEquiv F (W₀ U i)))).trans
      (LinearEquiv.piFinTwo R (fun i => openSections F (V U i)))

/-- Degree-one ordered Čech cochains are exactly the original overlap
sections, evaluated on the unique increasing pair. -/
def actualTwoOpenOrderedCech_oneEquiv :
    (C F U).X 1 ≃ₗ[R] openSections F (U false ⊓ U true) := by
  let e (s : tuple 1) : W U s.val = U false ⊓ U true :=
    (congrArg (fun s : tuple 1 => W U s.val) (degreeOneUnique s)).trans (W₁ U)
  let : Unique (tuple 1) := ⟨⟨t₁⟩, degreeOneUnique⟩
  exact (LinearEquiv.piCongrRight (fun s => WEquiv F (e s))).trans
    (LinearEquiv.funUnique (tuple 1) R (openSections F (U false ⊓ U true)))

private theorem restrict_map (A B A' B' : Opens X) (Aeq : A = A') (Beq : B = B')
    (h : B ≤ A) (h' : B' ≤ A') (x : openSections F A) :
    WEquiv F Beq (F.obj.map (homOfLE h).op x) =
      F.obj.map (homOfLE h').op (WEquiv F Aeq x) := by
  subst A'
  subst B'
  change (F.obj.map (𝟙 (op B))) (F.obj.map (homOfLE h).op x) =
    F.obj.map (homOfLE h').op (F.obj.map (𝟙 (op A)) x)
  rw [F.obj.map_id, F.obj.map_id]
  rfl

/-- The literal alternating differential of the ordered cover is the
original two-open difference under those exact coefficient equivalences. -/
theorem actualTwoOpenOrderedCech_differential (x : (C F U).X 0) :
    actualTwoOpenOrderedCech_oneEquiv F U ((C F U).d 0 1 x) =
      actualTwoOpenDifference F U (actualTwoOpenOrderedCech_zeroEquiv F U x) := by
  change WEquiv F (W₁ U) ((C F U).d 0 1 x t₁) =
    F.obj.map (homOfLE (show U false ⊓ U true ≤ U true from inf_le_right)).op
        (WEquiv F (W₀ U 1) (x (t₀ 1))) -
      F.obj.map (homOfLE (show U false ⊓ U true ≤ U false from inf_le_left)).op
        (WEquiv F (W₀ U 0) (x (t₀ 0)))
  rw [actualFiniteOrderedCechComplex_d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    map_add, map_neg, sub_eq_add_neg]
  let v (j : Fin 2) : tuple 0 := ⟨t₁.val ∘ j.succAbove,
    t₁.property.comp (Fin.strictMono_succAbove j)⟩
  have hv₀ : v 0 = t₀ 1 := Subtype.ext (funext fun k => by fin_cases k; rfl)
  have hv₁ : v 1 = t₀ 0 := Subtype.ext (funext fun k => by fin_cases k; rfl)
  have h (s : tuple 0) {j : Fin 2} (hs : s = t₀ j) (hW : W U t₁.val ≤ W U s.val)
      (hV : U false ⊓ U true ≤ V U j) :
      WEquiv F (W₁ U) (F.obj.map (homOfLE hW).op (x s)) =
        F.obj.map (homOfLE hV).op (WEquiv F (W₀ U j) (x (t₀ j))) := by
    subst s
    exact restrict_map F _ _ _ _ (W₀ U j) (W₁ U) hW hV (x (t₀ j))
  exact congrArg₂ (· + -·) (h (v 0) hv₀ _ inf_le_right) (h (v 1) hv₁ _ inf_le_left)

end WP.AlgebraicGeometry.AffineH1
