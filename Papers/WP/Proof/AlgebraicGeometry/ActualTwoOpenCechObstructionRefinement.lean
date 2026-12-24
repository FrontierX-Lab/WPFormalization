import Papers.WP.Proof.AlgebraicGeometry.FiniteOpenCoverCechLinearCohomology

/-! A two-open Čech obstruction is detected on a genuine finite
refinement of both of its original opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

variable {K : Type} [CommRing K] {X : Scheme.{0}}
  (F : TopCat.Sheaf (ModuleCat.{0} K) X) (O : Bool → X.Opens)

private abbrev S (U : X.Opens) := F.obj.obj (op U)
private abbrev W := O false ⊓ O true

private abbrev refinementRes {U V : X.Opens} (h : V ≤ U) : S F U →ₗ[K] S F V :=
  (F.obj.map (homOfLE h).op).hom

private theorem refinementRes_comp {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V) (a : S F U) :
    refinementRes F g (refinementRes F h a) = refinementRes F (g.trans h) a := by
  change F.obj.map (homOfLE g).op (F.obj.map (homOfLE h).op a) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private def signedPair {U V : X.Opens} (i j : Bool)
    (hi : U ≤ O i) (hj : V ≤ O j) : S F (W O) →ₗ[K] S F (U ⊓ V) := by
  cases i <;> cases j
  · exact 0
  · exact -refinementRes F (le_inf (inf_le_left.trans hi) (inf_le_right.trans hj))
  · exact refinementRes F (le_inf (inf_le_right.trans hj) (inf_le_left.trans hi))
  · exact 0

private theorem signedPair_same {U V : X.Opens} (i j : Bool) (h : i = j)
    (hi : U ≤ O i) (hj : V ≤ O j) : signedPair F O i j hi hj = 0 := by
  subst j
  cases i <;> rfl

private theorem signedPair_true_false {U V : X.Opens} (i j : Bool)
    (hi : i = true) (hj : j = false) (a : U ≤ O i) (b : V ≤ O j)
    (z : S F (W O)) :
    signedPair F O i j a b z =
      refinementRes F (le_inf (inf_le_right.trans (hj ▸ b)) (inf_le_left.trans (hi ▸ a))) z := by
  subst i
  subst j
  rfl

private theorem signedPairCocycle {U V T A : X.Opens} (i j k : Bool)
    (hi : U ≤ O i) (hj : V ≤ O j) (hk : T ≤ O k)
    (a : A ≤ U) (b : A ≤ V) (c : A ≤ T) (z : S F (W O)) :
    refinementRes F (le_inf a b) (signedPair F O i j hi hj z) +
      refinementRes F (le_inf b c) (signedPair F O j k hj hk z) =
        refinementRes F (le_inf a c) (signedPair F O i k hi hk z) := by
  cases i <;> cases j <;> cases k <;>
    simp only [signedPair, LinearMap.zero_apply, LinearMap.neg_apply, map_zero, map_neg,
      refinementRes_comp, zero_add, add_zero, neg_add_cancel, add_neg_cancel]

variable {m : ℕ} (U : Fin m → X.Opens) (label : Fin m → Bool)
  (hU : ∀ i, U i ≤ O (label i))

private def refinementCocycle : S F (W O) →ₗ[K] openCoverOneCocycleSubmodule F U where
  toFun z := ⟨fun i j => signedPair F O (label i) (label j) (hU i) (hU j) z, by
    intro i j k W hi hj hk
    exact signedPairCocycle F O _ _ _ (hU i) (hU j) (hU k) hi hj hk z⟩
  map_add' a b := by
    apply Subtype.ext
    funext i j
    exact map_add (signedPair F O _ _ (hU i) (hU j)) a b
  map_smul' a b := by
    apply Subtype.ext
    funext i j
    exact map_smul (signedPair F O _ _ (hU i) (hU j)) a b

/-- Overlap sections give their actual Čech classes on a finite refinement
that labels every open by one of the original opens. -/
def actualTwoOpenObstructionOnRefinement : S F (W O) →ₗ[K] OpenCoverLinearCechH1 F U :=
  (LinearMap.range (openCoverZeroLinearDifferential F U)).mkQ.comp
    (refinementCocycle F O U label hU)

set_option maxHeartbeats 800000 in
-- The zero class gives genuine local lifts, which glue separately on the two original opens.
/-- A zero refined class is exactly an actual two-open Čech coboundary
in the direction needed to detect a pole obstruction. -/
theorem actualTwoOpenObstructionOnRefinement_zero_lifts
    (hCover : ∀ i : Bool, (⨆ j : {j // label j = i}, U j.val) = O i)
    (z : S F (W O)) (hz : actualTwoOpenObstructionOnRefinement F O U label hU z = 0) :
    ∃ s₀ : S F (O false), ∃ s₁ : S F (O true),
      refinementRes F inf_le_right s₁ - refinementRes F inf_le_left s₀ = z := by
  change (LinearMap.range (openCoverZeroLinearDifferential F U)).mkQ
    (refinementCocycle F O U label hU z) = 0 at hz
  obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  have ht (i j : Fin m) :
      refinementRes F (inf_le_left : U i ⊓ U j ≤ U i) (u i) -
        refinementRes F (inf_le_right : U i ⊓ U j ≤ U j) (u j) =
          signedPair F O (label i) (label j) (hU i) (hU j) z :=
    congrArg (fun c => c.val i j) hu
  let E (b : Bool) := {i : Fin m // label i = b}
  let U' (b : Bool) (i : E b) := U i.val
  have hLe (b : Bool) (i : E b) : U' b i ≤ O b :=
    (hU i.val).trans (le_of_eq (congrArg O i.property))
  have hLocal (b : Bool) : ∃ s : S F (O b), ∀ i : E b, refinementRes F (hLe b i) s = u i.val := by
    let u' (i : E b) := u i.val
    have hp : TopCat.Presheaf.IsCompatible F.obj (U' b) u' := by
      intro i j
      change refinementRes F inf_le_left (u i.val) = refinementRes F inf_le_right (u j.val)
      apply sub_eq_zero.mp
      have h := ht i.val j.val
      rw [signedPair_same F O _ _ (i.property.trans j.property.symm)] at h
      exact h
    obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' F (U' b) (O b)
      (fun i => homOfLE (hLe b i)) (le_of_eq (hCover b).symm) u' hp
    exact ⟨s,hs⟩
  obtain ⟨s₀,hs₀⟩ := hLocal false
  obtain ⟨s₁,hs₁⟩ := hLocal true
  refine ⟨s₀,s₁,?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext F.property
  intro x hx
  have hx₀ : x ∈ iSup (U' false) := (hCover false).symm ▸ (show x ∈ O false from hx.1)
  have hx₁ : x ∈ iSup (U' true) := (hCover true).symm ▸ (show x ∈ O true from hx.2)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx₁
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx₀
  let L := U i.val ⊓ U j.val
  let hL : L ≤ W O := le_inf (inf_le_right.trans (hLe false j))
    (inf_le_left.trans (hLe true i))
  refine ⟨L,hL,⟨hi,hj⟩,?_⟩
  change refinementRes F hL (refinementRes F inf_le_right s₁ -
    refinementRes F inf_le_left s₀) = refinementRes F hL z
  rw [map_sub, refinementRes_comp, refinementRes_comp,
    ← refinementRes_comp F (hLe true i) (inf_le_left : L ≤ U i.val),
    ← refinementRes_comp F (hLe false j) (inf_le_right : L ≤ U j.val), hs₁, hs₀]
  have hp : signedPair F O (label i.val) (label j.val) (hU i.val) (hU j.val) z =
      refinementRes F hL z :=
    signedPair_true_false F O _ _ i.property j.property (hU i.val) (hU j.val) z
  exact (ht i.val j.val).trans hp

/-- The original refined two-open overlap cocycle before passing to its cohomology class. -/
abbrev actualTwoOpenRefinementCocycle : S F (W O) →ₗ[K] openCoverOneCocycleSubmodule F U :=
  refinementCocycle F O U label hU

/-- The existing obstruction is the quotient class of this very cocycle. -/
theorem actualTwoOpenObstructionOnRefinement_eq_cocycleClass (z : S F (W O)) :
    actualTwoOpenObstructionOnRefinement F O U label hU z =
      (LinearMap.range (openCoverZeroLinearDifferential F U)).mkQ
        (actualTwoOpenRefinementCocycle F O U label hU z) := rfl

/-- There is no overlap contribution between two opens labelled by the same original open. -/
theorem actualTwoOpenRefinementCocycle_apply_of_same (i j : Fin m) (z : S F (W O))
    (h : label i = label j) :
    (actualTwoOpenRefinementCocycle F O U label hU z).val i j = 0 := by
  change signedPair F O (label i) (label j) (hU i) (hU j) z = 0
  exact LinearMap.congr_fun (signedPair_same F O _ _ h (hU i) (hU j)) z

private theorem signedPair_false_true {U V : X.Opens} (i j : Bool)
    (hi : i = false) (hj : j = true) (a : U ≤ O i) (b : V ≤ O j) (z : S F (W O)) :
    signedPair F O i j a b z =
      -refinementRes F (le_inf (inf_le_left.trans (hi ▸ a)) (inf_le_right.trans (hj ▸ b))) z := by
  subst i
  subst j
  rfl

/-- On an overlap from the first original open to the second, the cocycle is minus restriction. -/
theorem actualTwoOpenRefinementCocycle_apply_of_false_true (i j : Fin m) (z : S F (W O))
    (hi : label i = false) (hj : label j = true) :
    (actualTwoOpenRefinementCocycle F O U label hU z).val i j =
      -refinementRes F (le_inf (inf_le_left.trans (hi ▸ hU i))
        (inf_le_right.trans (hj ▸ hU j))) z :=
  signedPair_false_true F O _ _ hi hj (hU i) (hU j) z

/-- The reverse overlap carries the positive restriction of the same section. -/
theorem actualTwoOpenRefinementCocycle_apply_of_true_false (i j : Fin m) (z : S F (W O))
    (hi : label i = true) (hj : label j = false) :
    (actualTwoOpenRefinementCocycle F O U label hU z).val i j =
      refinementRes F (le_inf (inf_le_right.trans (hj ▸ hU j))
        (inf_le_left.trans (hi ▸ hU i))) z :=
  signedPair_true_false F O _ _ hi hj (hU i) (hU j) z

end WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.AffineH1

variable {K : Type} [CommRing K] {X : Scheme.{0}} {m : ℕ}
  (F : TopCat.Sheaf (ModuleCat.{0} K) X) (O : Bool → X.Opens)
  (U : Fin m → X.Opens) (label : Fin m → Bool) (hU : ∀ i, U i ≤ O (label i))

/-- An actual difference of sections on the two original opens gives zero
obstruction on the literal refinement. -/
theorem actualTwoOpenObstructionOnRefinement_zero_of_difference
    (a : S F (O false)) (b : S F (O true)) (z : S F (W O))
    (hz : refinementRes F inf_le_right b - refinementRes F inf_le_left a = z) :
    actualTwoOpenObstructionOnRefinement F O U label hU z = 0 := by
  let s : ∀ k : Bool, S F (O k)
    | false => a
    | true => b
  let t (i : Fin m) := refinementRes F (hU i) (s (label i))
  rw [actualTwoOpenObstructionOnRefinement_eq_cocycleClass, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨t, Subtype.ext ?_⟩
  funext i j
  change refinementRes F inf_le_left (t i) - refinementRes F inf_le_right (t j) =
    signedPair F O (label i) (label j) (hU i) (hU j) z
  dsimp only [t]
  rw [refinementRes_comp, refinementRes_comp]
  have hPair {P Q : X.Opens} (k l : Bool) (hP : P ≤ O k) (hQ : Q ≤ O l) :
      refinementRes F (inf_le_left.trans hP) (s k) -
        refinementRes F (inf_le_right.trans hQ) (s l) = signedPair F O k l hP hQ z := by
    cases k <;> cases l <;> simp only [s, signedPair, LinearMap.zero_apply, sub_self]
    · rw [← hz, LinearMap.neg_apply, map_sub, refinementRes_comp, refinementRes_comp, neg_sub]
    · rw [← hz, map_sub, refinementRes_comp, refinementRes_comp]
  exact hPair (label i) (label j) (hU i) (hU j)


end WP.AlgebraicGeometry.AffineH1
