import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1

/-! Čech one-cocycles only depend on the sheaf on the pairwise overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

abbrev Sec (F : TopCat.Sheaf (ModuleCat.{0} K) X) (V : X.Opens) := F.obj.obj (op V)

abbrev cut (F : TopCat.Sheaf (ModuleCat.{0} K) X) {V W : X.Opens} (h : W ≤ V) :
    Sec F V →ₗ[K] Sec F W := (F.obj.map (homOfLE h).op).hom

theorem cut_cut {V W T : X.Opens} (h : W ≤ V) (l : T ≤ W) (x : Sec F V) :
    cut F l (cut F h x) = cut F (l.trans h) x := by
  change (F.obj.map (homOfLE h).op ≫ F.obj.map (homOfLE l).op) x = _
  rw [← Functor.map_comp]
  rfl

/-- A compatible identification of the two sheaves on an open set. -/
structure Identification (F G : TopCat.Sheaf (ModuleCat.{0} K) X) (V : X.Opens) where
  equiv : ∀ {W : X.Opens}, W ≤ V → (Sec F W ≃ₗ[K] Sec G W)
  restrict : ∀ {W T : X.Opens} (h : W ≤ V) (l : T ≤ W) (x : Sec F W),
    cut G l (equiv h x) = equiv (l.trans h) (cut F l x)

namespace Identification

variable (E : Identification F G V)
    (hU : ∀ i j, i ≠ j → U i ⊓ U j ≤ V)

def symm : Identification G F V where
  equiv h := (E.equiv h).symm
  restrict h l x := by
    apply (E.equiv (l.trans h)).injective
    rw [← E.restrict h l, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem diagonal (x : openCoverOneCocycleSubmodule F U) (i : Fin m) :
    x.val i i = 0 := by
  have h := x.property i i i (U i ⊓ U i) inf_le_left inf_le_left inf_le_left
  change cut F (le_refl _) (x.val i i) + cut F (le_refl _) (x.val i i) =
    cut F (le_refl _) (x.val i i) at h
  have he : cut F (le_refl _) (x.val i i) = x.val i i := by
    change F.obj.map (𝟙 (op (U i ⊓ U i))) _ = _
    rw [F.obj.map_id]
    rfl
  rw [he] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

private def entry (i j : Fin m) : Sec F (U i ⊓ U j) →ₗ[K] Sec G (U i ⊓ U j) :=
  if h : i = j then 0 else (E.equiv (hU i j h)).toLinearMap

private theorem entry_cut (x : openCoverOneCocycleSubmodule F U)
    (i j : Fin m) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (h : W ≤ V) :
    cut G (le_inf hi hj) (E.entry hU i j (x.val i j)) =
      E.equiv h (cut F (le_inf hi hj) (x.val i j)) := by
  by_cases hij : i = j
  · subst j
    rw [diagonal, map_zero, map_zero, map_zero, map_zero]
  · rw [entry, dite_eq_right hij]
    exact E.restrict _ _ _

/-- The induced linear map of cocycles. -/
def cycles : openCoverOneCocycleSubmodule F U →ₗ[K] openCoverOneCocycleSubmodule G U where
  toFun x := ⟨fun i j => E.entry hU i j (x.val i j), by
    intro i j k W hi hj hk
    change cut G (le_inf hi hj) (E.entry hU i j (x.val i j)) +
      cut G (le_inf hj hk) (E.entry hU j k (x.val j k)) =
      cut G (le_inf hi hk) (E.entry hU i k (x.val i k))
    by_cases h : W ≤ V
    · rw [E.entry_cut hU x i j W hi hj h, E.entry_cut hU x j k W hj hk h,
        E.entry_cut hU x i k W hi hk h, ← map_add]
      exact congrArg (E.equiv h) (x.property i j k W hi hj hk)
    · have h₁ : i = j := Classical.byContradiction fun e => h ((le_inf hi hj).trans (hU i j e))
      have h₂ : j = k := Classical.byContradiction fun e => h ((le_inf hj hk).trans (hU j k e))
      subst i k
      rw [diagonal, map_zero, map_zero, add_zero]⟩
  map_add' x y := Subtype.ext (funext fun i => funext fun j => map_add (E.entry hU i j) _ _)
  map_smul' a x := Subtype.ext (funext fun i => funext fun j => map_smul (E.entry hU i j) _ _)

private theorem inv_cycles (x : openCoverOneCocycleSubmodule F U) :
    E.symm.cycles hU (E.cycles hU x) = x := by
  apply Subtype.ext
  funext i j
  change E.symm.entry hU i j (E.entry hU i j (x.val i j)) = x.val i j
  by_cases h : i = j
  · subst j
    rw [diagonal, map_zero, map_zero]
  · rw [entry, entry, dite_eq_right h, dite_eq_right h]
    exact (E.equiv _).symm_apply_apply _

def compareCycles :
    openCoverOneCocycleSubmodule F U ≃ₗ[K] openCoverOneCocycleSubmodule G U where
  __ := E.cycles hU
  invFun := E.symm.cycles hU
  left_inv := E.inv_cycles hU
  right_inv := E.symm.inv_cycles hU

theorem compareCycles_apply (x : openCoverOneCocycleSubmodule F U) (i j : Fin m) (h : i ≠ j) :
    (E.compareCycles hU x).val i j = E.equiv (hU i j h) (x.val i j) := by
  change E.entry hU i j (x.val i j) = _
  rw [entry, dite_eq_right h]
  rfl

end Identification

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
