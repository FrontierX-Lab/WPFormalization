import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne

/-! Simultaneous principal parts when each pole occurs in just one covering open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : Scheme.{0}} {m : ℕ}
  (F : TopCat.Sheaf (ModuleCat.{0} R) X) (U : Fin m → X.Opens) (B : X.Opens)
  (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B)

private abbrev S (V : X.Opens) := F.obj.obj (op V)
private abbrev poleRes {V W : X.Opens} (h : V ≤ W) : S F W →ₗ[R] S F V :=
  (F.obj.map (homOfLE h).op).hom

private theorem restrict_twice {V W A : X.Opens} (h : V ≤ W) (g : W ≤ A) (x : S F A) :
    poleRes F h (poleRes F g x) = poleRes F (h.trans g) x := by
  change F.obj.map (homOfLE h).op (F.obj.map (homOfLE g).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Local polar expressions need only be sections away from the support. -/
abbrev ActualExclusivePoleParts := ∀ i, S F (U i ⊓ B)

private def pair (i j : Fin m) : ActualExclusivePoleParts F U B →ₗ[R] S F (U i ⊓ U j) :=
  if h : i = j then 0 else
    (poleRes F (le_inf inf_le_right (hOff i j h))).comp (LinearMap.proj j) -
      (poleRes F (le_inf inf_le_left (hOff i j h))).comp (LinearMap.proj i)

private theorem pair_restrict (z : ActualExclusivePoleParts F U B)
    (i j : Fin m) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (hb : V ≤ B) :
    poleRes F (le_inf hi hj) (pair F U B hOff i j z) =
      poleRes F (le_inf hj hb) (z j) - poleRes F (le_inf hi hb) (z i) := by
  by_cases h : i = j
  · subst j
    simp [pair]
  · rw [pair, dite_eq_right h]
    change poleRes F (le_inf hi hj) (poleRes F (le_inf inf_le_right (hOff i j h)) (z j) -
      poleRes F (le_inf inf_le_left (hOff i j h)) (z i)) = _
    rw [map_sub, restrict_twice, restrict_twice]

private theorem triangle (z : ActualExclusivePoleParts F U B)
    (i j k : Fin m) (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k) :
    poleRes F (le_inf hi hj) (pair F U B hOff i j z) +
      poleRes F (le_inf hj hk) (pair F U B hOff j k z) =
        poleRes F (le_inf hi hk) (pair F U B hOff i k z) := by
  by_cases hb : V ≤ B
  · rw [pair_restrict F U B hOff z i j hi hj hb, pair_restrict F U B hOff z j k hj hk hb,
      pair_restrict F U B hOff z i k hi hk hb]
    rw [add_comm, sub_add_sub_cancel]
  · have hij : i = j := Classical.byContradiction fun h => hb ((le_inf hi hj).trans (hOff i j h))
    have hik : i = k := Classical.byContradiction fun h => hb ((le_inf hi hk).trans (hOff i k h))
    subst j k
    simp [pair]

/-- The overlap of two distinct charts avoids all pole sections, so the
difference of the two local polar expressions is a regular one-cocycle. -/
def actualExclusivePoleCocycle :
    ActualExclusivePoleParts F U B →ₗ[R] openCoverOneCocycleSubmodule F U where
  toFun z := ⟨fun i j => pair F U B hOff i j z, triangle F U B hOff z⟩
  map_add' x y := Subtype.ext (funext fun i => funext fun j => map_add (pair F U B hOff i j) x y)
  map_smul' r x := Subtype.ext (funext fun i => funext fun j => map_smul (pair F U B hOff i j) r x)

/-- Restriction to a pair of subopens away from the poles reads the literal difference. -/
theorem actualExclusivePoleCocycle_restrict (z : ActualExclusivePoleParts F U B)
    (i j : Fin m) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (hb : V ≤ B) :
    poleRes F (le_inf hi hj) ((actualExclusivePoleCocycle F U B hOff z).val i j) =
      poleRes F (le_inf hj hb) (z j) - poleRes F (le_inf hi hb) (z i) :=
  pair_restrict F U B hOff z i j hi hj hb

private abbrev C := actualFiniteOrderedCechComplex F U

/-- Ordered cocycles for simultaneous principal parts. -/
def actualExclusivePoleOrderedCycle :
    ActualExclusivePoleParts F U B →ₗ[R] LinearMap.ker ((C F U).d 1 2).hom :=
  (actualFiniteOrderedCechOneCyclesEquiv F U).toLinearMap.comp
    (actualExclusivePoleCocycle F U B hOff)

set_option maxHeartbeats 950000 in
-- The full zero-cochain and its restrictions to the punctured opens use different index families.
/-- A boundary yields a single actual section on the common complement
with all the prescribed polar expressions, up to regular functions. -/
theorem exists_actualExclusivePoleSections (hU : iSup U = ⊤)
    (z : ActualExclusivePoleParts F U B)
    (hz : (actualExclusivePoleOrderedCycle F U B hOff z).val ∈
      LinearMap.range ((C F U).d 0 1).hom) :
    ∃ f : S F B, ∀ i, ∃ a : S F (U i),
      poleRes F (show U i ⊓ B ≤ B from inf_le_right) f = poleRes F inf_le_left a + z i := by
  obtain ⟨a, ha⟩ := (actualFiniteOrderedCechOneCyclesEquiv_mem_boundary_iff F U
    (actualExclusivePoleCocycle F U B hOff z)).mp hz
  let V (i : Fin m) := U i ⊓ B
  let y (i : Fin m) : S F (V i) := poleRes F inf_le_left (a i) + z i
  have hV : B ≤ iSup V := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U from by rw [hU]; trivial)
    exact Opens.mem_iSup.mpr ⟨i, hi, hx⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.obj V y := by
    intro i j
    let L := V i ⊓ V j
    have hi : L ≤ U i := inf_le_left.trans inf_le_left
    have hj : L ≤ U j := inf_le_right.trans inf_le_left
    have hb : L ≤ B := inf_le_left.trans inf_le_right
    have hpair : poleRes F inf_le_left (a i) - poleRes F inf_le_right (a j) =
        (actualExclusivePoleCocycle F U B hOff z).val i j :=
      congrArg (fun c => c.val i j) ha
    have h := congrArg (poleRes F (le_inf hi hj)) hpair
    rw [map_sub, restrict_twice, restrict_twice, actualExclusivePoleCocycle_restrict
      F U B hOff z i j hi hj hb] at h
    change poleRes F (show L ≤ V i from inf_le_left) (y i) =
      poleRes F (show L ≤ V j from inf_le_right) (y j)
    dsimp only [y]
    rw [map_add, map_add, restrict_twice, restrict_twice]
    exact (sub_eq_sub_iff_add_eq_add.mp h).trans (add_comm _ _)
  obtain ⟨f, hf, _⟩ := TopCat.Sheaf.existsUnique_gluing' F V B
    (fun _ => homOfLE inf_le_right) hV y hcompat
  exact ⟨f, fun i => ⟨a i, hf i⟩⟩

end WP.AlgebraicGeometry.AffineH1
