import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionGluing

/-! Computing in the normalized frames of a glued line precisely
recovers its original module comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev ringRes {U V : X.Opens} (h : V ≤ U) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem ringRes_self {V : X.Opens} (h : V ≤ V) : ringRes h = RingHom.id Γ(X, V) := by
  change (X.presheaf.map ((𝟙 V).op)).hom = RingHom.id Γ(X, V)
  rw [op_id, X.presheaf.map_id]
  rfl

private theorem ringRes_comp {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (s : Γ(X, U)) :
    ringRes k (ringRes h s) = ringRes (k.trans h) s := by
  change X.presheaf.map (homOfLE k).op (X.presheaf.map (homOfLE h).op s) =
    X.presheaf.map (homOfLE (k.trans h)).op s
  rw [← X.presheaf.map_comp_apply]
  rfl

variable
  (diag : ∀ i, ringRes (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
  (cocycle : ∀ i j k,
    let T := O i ⊓ (O j ⊓ O k)
    ringRes (show T ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left)) (u i j) *
      ringRes (show T ≤ O j ⊓ O k from inf_le_right) (u j k) =
      ringRes (show T ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (u i k))
  {M : X.Modules} (a : M ≅ actualZariskiGluedLine O u)

/-- The normalized frames of an actual glued line induce actual frames
of any module equipped with that gluing comparison. -/
def actualRankOneFrameOfGluedLineIso (i : ι) :
    M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)) :=
  (SheafOfModules.overFunctor X.ringCatSheaf (O i)).mapIso a ≪≫
    actualZariskiGluedLine_overFrame O u diag cocycle i

private abbrev A := actualRankOneFrameOfGluedLineIso O u diag cocycle a

private abbrev U (i j : ι) : Γ(X, O i ⊓ O j) :=
  actualOpenFrameTransition O (A O u diag cocycle a) i j

/-- Reading normalized pulled frames gives exactly the supplied actual
overlap coefficients. -/
theorem actualRankOneFrameOfGluedLineIso_transition : U O u diag cocycle a = u := by
  funext i j
  let W := O i ⊓ O j
  let hi : W ≤ O i := inf_le_left
  let hj : W ≤ O j := inf_le_right
  let B := actualZariskiGluedLine_overFrame O u diag cocycle
  let s := (actualOpenFrameSections (A O u diag cocycle a j) hj).symm (1 : Γ(X, W))
  let t := a.hom.val.app (op W) s
  have hs : actualOpenFrameSections (A O u diag cocycle a j) hj s = 1 :=
    (actualOpenFrameSections (A O u diag cocycle a j) hj).apply_symm_apply 1
  have ht : actualOpenFrameSections (B j) hj t = 1 := hs
  have hA := actualOpenFrameTransition_sections O (A O u diag cocycle a) (i := i) (j := j) hi hj s
  have hB := actualZariskiGluedLine_overFrame_transition O u diag cocycle hi hj t
  change actualOpenFrameSections (B i) hi t =
    ringRes (le_inf hi hj) (u i j) * actualOpenFrameSections (B j) hj t at hB
  rw [hs, mul_one] at hA
  rw [ht, mul_one] at hB
  have hAB : actualOpenFrameSections (A O u diag cocycle a i) hi s =
    actualOpenFrameSections (B i) hi t := rfl
  have h := hA.symm.trans (hAB.trans hB)
  change ringRes (le_inf hi hj) (U O u diag cocycle a i j) =
    ringRes (le_inf hi hj) (u i j) at h
  rw [ringRes_self (le_inf hi hj)] at h
  exact h

private theorem coefficient_eqToHom {w v : ∀ i j, Γ(X, O i ⊓ O j)} (h : w = v)
    (V : X.Opens) (s : Γ(actualZariskiGluedLine O w, V)) (i : ι) :
    ((eqToHom (congrArg (actualZariskiGluedLine O) h)).val.app (op V) s).val i = s.val i := by
  subst v
  rfl

private theorem coordinates_coefficient (cover : iSup O = ⊤) (V : X.Opens)
    (s : Γ(M, V)) (i : ι) :
    ((actualRankOneCoordinatesIso O (A O u diag cocycle a) cover).hom.val.app
      (op V) s).val i = (a.hom.val.app (op V) s).val i := by
  let W := V ⊓ O i
  let h : W ≤ V := inf_le_left
  let h' : W ≤ O i := inf_le_right
  let l : W ≤ W ⊓ O i := le_inf le_rfl h'
  let t := a.hom.val.app (op V) s
  have hNat : a.hom.val.app (op W) (M.val.map (homOfLE h).op s) =
      (actualZariskiGluedLine O u).val.map (homOfLE h).op t :=
    PresheafOfModules.naturality_apply a.hom.val (homOfLE h).op s
  change actualOpenFrameSections (actualZariskiGluedLine_overFrame O u diag cocycle i) h'
      (a.hom.val.app (op W) (M.val.map (homOfLE h).op s)) = t.val i
  rw [hNat]
  change ringRes l (ringRes (inf_le_inf_right (O i) h) (t.val i)) = t.val i
  rw [ringRes_comp, ringRes_self]
  rfl

/-- Reconstructing the line in the recovered actual frames gives the original module
isomorphism on every section, with only the literal transition equality. -/
theorem actualRankOneCoordinatesIso_ofGluedLineIso (cover : iSup O = ⊤) :
    actualRankOneCoordinatesIso O (A O u diag cocycle a) cover ≪≫
      eqToIso (congrArg (actualZariskiGluedLine O)
        (actualRankOneFrameOfGluedLineIso_transition O u diag cocycle a)) = a := by
  apply Iso.ext
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  funext i
  change ((eqToHom (congrArg (actualZariskiGluedLine O)
      (actualRankOneFrameOfGluedLineIso_transition O u diag cocycle a))).val.app (op V)
        ((actualRankOneCoordinatesIso O (A O u diag cocycle a) cover).hom.val.app
          (op V) s)).val i = (a.hom.val.app (op V) s).val i
  rw [coefficient_eqToHom O (actualRankOneFrameOfGluedLineIso_transition O u diag cocycle a)]
  exact coordinates_coefficient O u diag cocycle a cover V s i


/-- A covering subfamily of actual glued charts inherits the identical
normalized frames from the larger actual gluing comparison. -/
theorem actualRankOneFrameOfGluedLineIso_subcover {κ : Type} (r : κ → ι)
    (cover : (⨆ k, O (r k)) = ⊤) (k : κ) :
    actualRankOneFrameOfGluedLineIso (fun j => O (r j)) (fun j l => u (r j) (r l))
      (fun j => diag (r j)) (fun j l m => cocycle (r j) (r l) (r m))
      (a ≪≫ actualZariskiGluedLine_subcoverIso O u diag cocycle r cover) k =
    actualRankOneFrameOfGluedLineIso O u diag cocycle a (r k) := by
  apply Iso.ext
  simp only [actualRankOneFrameOfGluedLineIso, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  change _ ≫ ((SheafOfModules.overFunctor X.ringCatSheaf (O (r k))).map
      (actualZariskiGluedLine_subcoverHom O u r) ≫ _) = _
  rw [actualZariskiGluedLine_subcoverHom_overFrame O u diag cocycle r k]

/-- Replacing the supplied overlap coefficients by an equal family
leaves each normalized frame unchanged. -/
theorem actualRankOneFrameOfGluedLineIso_congr
    (v : ∀ i j, Γ(X, O i ⊓ O j)) (h : u = v)
    (diag' : ∀ i, ringRes (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (v i i) = 1)
    (cocycle' : ∀ i j k,
      let T := O i ⊓ (O j ⊓ O k)
      ringRes (show T ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (v i j) *
        ringRes (show T ≤ O j ⊓ O k from inf_le_right) (v j k) =
        ringRes (show T ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
          (v i k)) (i : ι) :
    actualRankOneFrameOfGluedLineIso O v diag' cocycle'
      (a ≪≫ eqToIso (congrArg (actualZariskiGluedLine O) h)) i =
    actualRankOneFrameOfGluedLineIso O u diag cocycle a i := by
  subst v
  change actualRankOneFrameOfGluedLineIso O u diag cocycle (a ≪≫ Iso.refl _) i = _
  rw [Iso.trans_refl]

end WP.AlgebraicGeometry
