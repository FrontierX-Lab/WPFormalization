import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne

/-! Repeating a finite open cover against two charts and carrying actual ordered boundaries. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

variable {X : Scheme.{0}} {m : ℕ}

/-- Use each original open once for each chart, without discarding empty intersections. -/
def actualProjectionRepeatedIndex (m : ℕ) :
    Fin (Fintype.card (Fin m × Bool)) ≃ Fin m × Bool :=
  (Fintype.equivFin (Fin m × Bool)).symm

abbrev actualProjectionRepeatedVertex (m : ℕ) (i : Fin (Fintype.card (Fin m × Bool))) :=
  (actualProjectionRepeatedIndex m i).1

abbrev actualProjectionRepeatedLabel (m : ℕ) (i : Fin (Fintype.card (Fin m × Bool))) :=
  (actualProjectionRepeatedIndex m i).2

/-- The original geometric opens cut by the two charts. The chart labels need only
exist on this fibre. -/
def actualProjectionRepeatedCover (U : Fin m → X.Opens) (O : Bool → X.Opens)
    (i : Fin (Fintype.card (Fin m × Bool))) : X.Opens :=
  U (actualProjectionRepeatedVertex m i) ⊓ O (actualProjectionRepeatedLabel m i)

/-- Every chart is covered by exactly the intersections carrying its own label. -/
theorem actualProjectionRepeatedCover_label (U : Fin m → X.Opens) (hU : iSup U = ⊤)
    (O : Bool → X.Opens) (b : Bool) :
    (⨆ i : {i // actualProjectionRepeatedLabel m i = b},
      actualProjectionRepeatedCover U O i.val) = O b := by
  apply le_antisymm
  · apply iSup_le
    intro i
    exact inf_le_right.trans (le_of_eq (congrArg O i.property))
  · intro x hx
    have hxU : x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxU
    obtain ⟨i, hi⟩ := (actualProjectionRepeatedIndex m).surjective (j, b)
    have h₁ : actualProjectionRepeatedVertex m i = j := congrArg Prod.fst hi
    have h₂ : actualProjectionRepeatedLabel m i = b := congrArg Prod.snd hi
    refine Opens.mem_iSup.mpr ⟨⟨i, h₂⟩, ?_⟩
    change x ∈ U (actualProjectionRepeatedVertex m i) ⊓ O (actualProjectionRepeatedLabel m i)
    rw [h₁, h₂]
    exact ⟨hj, hx⟩

section Refinement

variable {R : Type} [CommRing R] (F : TopCat.Sheaf (ModuleCat.{0} R) X)
  (U : Fin m → X.Opens) {k : ℕ} (V : Fin k → X.Opens)
  (r : Fin k → Fin m) (hr : ∀ i, V i ≤ U (r i))

private abbrev refRes {A B : X.Opens} (h : A ≤ B) :=
  (F.obj.map (homOfLE h).op).hom

private theorem refRes_comp {A B C : X.Opens} (h : A ≤ B) (g : B ≤ C)
    (x : F.obj.obj (op C)) : refRes F h (refRes F g x) = refRes F (h.trans g) x := by
  change F.obj.map (homOfLE h).op (F.obj.map (homOfLE g).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private abbrev pairLe (i j : Fin k) : V i ⊓ V j ≤ U (r i) ⊓ U (r j) :=
  inf_le_inf (hr i) (hr j)

/-- Restrict a full cocycle before returning to ordered pairs. This works for
arbitrary index maps, including repetitions and reversals. -/
def actualPairCocycleRefinement :
    openCoverOneCocycleSubmodule F U →ₗ[R] openCoverOneCocycleSubmodule F V where
  toFun z := ⟨fun i j => refRes F (pairLe U V r hr i j) (z.val (r i) (r j)), by
    intro i j l W hi hj hl
    change refRes F (le_inf hi hj) (refRes F (pairLe U V r hr i j) (z.val (r i) (r j))) +
        refRes F (le_inf hj hl) (refRes F (pairLe U V r hr j l) (z.val (r j) (r l))) =
      refRes F (le_inf hi hl) (refRes F (pairLe U V r hr i l) (z.val (r i) (r l)))
    rw [refRes_comp, refRes_comp, refRes_comp]
    exact z.property (r i) (r j) (r l) W (hi.trans (hr i)) (hj.trans (hr j))
      (hl.trans (hr l))⟩
  map_add' z z' := by
    apply Subtype.ext
    funext i j
    exact map_add (refRes F (pairLe U V r hr i j)) _ _
  map_smul' a z := by
    apply Subtype.ext
    funext i j
    exact map_smul (refRes F (pairLe U V r hr i j)) a _

/-- A coboundary restricts to the coboundary of the restricted original local sections. -/
theorem actualPairCocycleRefinement_boundary (a : ∀ i, F.obj.obj (op (U i))) :
    actualPairCocycleRefinement F U V r hr (openCoverZeroLinearDifferential F U a) =
      openCoverZeroLinearDifferential F V (fun i => refRes F (hr i) (a (r i))) := by
  apply Subtype.ext
  funext i j
  change refRes F (pairLe U V r hr i j)
      (refRes F inf_le_left (a (r i)) - refRes F inf_le_right (a (r j))) =
    refRes F inf_le_left (refRes F (hr i) (a (r i))) -
      refRes F inf_le_right (refRes F (hr j) (a (r j)))
  rw [map_sub, refRes_comp, refRes_comp, refRes_comp, refRes_comp]

private abbrev C {n : ℕ} (W : Fin n → X.Opens) := actualFiniteOrderedCechComplex F W
private abbrev Z {n : ℕ} (W : Fin n → X.Opens) := LinearMap.ker ((C F W).d 1 2).hom

/-- The original ordered complex admits a degree-one cycle restriction to any refinement. -/
def actualOrderedOneCycleRefinement : Z F U →ₗ[R] Z F V :=
  (actualFiniteOrderedCechOneCyclesEquiv F V).toLinearMap.comp
    ((actualPairCocycleRefinement F U V r hr).comp
      (actualFiniteOrderedCechOneCyclesEquiv F U).symm.toLinearMap)

/-- The repeated refinement preserves the original ordered boundary subspace. -/
theorem actualOrderedOneCycleRefinement_mem_boundary (z : Z F U)
    (hz : z.val ∈ LinearMap.range ((C F U).d 0 1).hom) :
    (actualOrderedOneCycleRefinement F U V r hr z).val ∈ LinearMap.range ((C F V).d 0 1).hom := by
  let e := actualFiniteOrderedCechOneCyclesEquiv F U
  have h : e.symm z ∈ LinearMap.range (openCoverZeroLinearDifferential F U) := by
    apply (actualFiniteOrderedCechOneCyclesEquiv_mem_boundary_iff F U _).mp
    rw [show actualFiniteOrderedCechOneCyclesEquiv F U (e.symm z) = z from e.apply_symm_apply z]
    exact hz
  apply (actualFiniteOrderedCechOneCyclesEquiv_mem_boundary_iff F V
    (actualPairCocycleRefinement F U V r hr (e.symm z))).mpr
  obtain ⟨a, ha⟩ := h
  rw [← ha, actualPairCocycleRefinement_boundary]
  exact LinearMap.mem_range_self _ _

end Refinement

end WP.AlgebraicGeometry.AffineH1
