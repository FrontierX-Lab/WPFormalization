import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingGrading

/-! Restricting to an actual covering subfamily preserves the graded
section ring and its original homogeneous section coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι κ ν : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j)) (r : κ → ι)

private abbrev selectsOpen (k : κ) := O (r k)
private abbrev selectsTransition (k l : κ) := u (r k) (r l)

private abbrev Grade (d : ℕ) := actualZariskiLinePowerSections O u d
private abbrev NewGrade (d : ℕ) :=
  actualZariskiLinePowerSections (selectsOpen O r) (selectsTransition O u r) d

/-- Restrict an actual homogeneous power to the chosen frame indices. -/
def actualZariskiLinePowerSections_subcover (d : ℕ) : Grade O u d →+ NewGrade O u r d :=
  let m := (actualZariskiGluedLine_subcoverHom O (fun i j => u i j ^ d) r).val.app (op ⊤)
  m.hom.toAddMonoidHom

/-- Keeping the sections on a chosen subfamily is a graded map of the
actual homogeneous ring, whether or not the subfamily is covering. -/
def actualZariskiLineSectionRing_subcoverHom :
    actualZariskiLineSectionRing O u →+*
      actualZariskiLineSectionRing (selectsOpen O r) (selectsTransition O u r) := by
  let sel := actualZariskiLinePowerSections_subcover O u r
  exact DirectSum.toSemiring
    (fun d => (DirectSum.of (NewGrade O u r) d).comp (sel d))
    (congrArg (DirectSum.of (NewGrade O u r) 0) (Subtype.ext (by rfl))) (fun a b => by
      change DirectSum.of (NewGrade O u r) _ (sel _ (actualZariskiLinePowerSections_mul O u a b)) =
        DirectSum.of (NewGrade O u r) _ (sel _ a) * DirectSum.of (NewGrade O u r) _ (sel _ b)
      have h : sel _ (actualZariskiLinePowerSections_mul O u a b) =
          actualZariskiLinePowerSections_mul (selectsOpen O r) (selectsTransition O u r)
            (sel _ a) (sel _ b) := by
        apply Subtype.ext
        rfl
      rw [h]
      exact (actualZariskiLineSectionRing_of_mul_of (selectsOpen O r) (selectsTransition O u r)
        _ _).symm)

/-- On each homogeneous section, the actual map keeps the literal
coefficients of the selected original charts. -/
theorem actualZariskiLineSectionRing_subcoverHom_of (d : ℕ) (a : Grade O u d) :
    actualZariskiLineSectionRing_subcoverHom O u r (DirectSum.of (Grade O u) d a) =
      DirectSum.of (NewGrade O u r) d (actualZariskiLinePowerSections_subcover O u r d a) := by
  unfold actualZariskiLineSectionRing_subcoverHom
  exact DirectSum.toSemiring_of _ _ _ d a

/-- Restricting to subfamilies composes on the original section ring. -/
theorem actualZariskiLineSectionRing_subcoverHom_comp (s : ν → κ) :
    (actualZariskiLineSectionRing_subcoverHom (selectsOpen O r) (selectsTransition O u r) s).comp
      (actualZariskiLineSectionRing_subcoverHom O u r) =
    actualZariskiLineSectionRing_subcoverHom O u (r ∘ s) := by
  apply DirectSum.ringHom_ext
  intro d a
  change actualZariskiLineSectionRing_subcoverHom (selectsOpen O r) (selectsTransition O u r) s
      (actualZariskiLineSectionRing_subcoverHom O u r (DirectSum.of (Grade O u) d a)) =
    actualZariskiLineSectionRing_subcoverHom O u (r ∘ s) (DirectSum.of (Grade O u) d a)
  rw [actualZariskiLineSectionRing_subcoverHom_of, actualZariskiLineSectionRing_subcoverHom_of,
    actualZariskiLineSectionRing_subcoverHom_of]
  rfl

/-- The subfamily comparison preserves the original degree-zero
structure section in the literal ring. -/
theorem actualZariskiLineSectionRing_subcoverHom_structureMap (s : Γ(X, ⊤)) :
    actualZariskiLineSectionRing_subcoverHom O u r
      (actualZariskiLineSectionRing_structureMap O u s) =
    actualZariskiLineSectionRing_structureMap (selectsOpen O r) (selectsTransition O u r) s := by
  change actualZariskiLineSectionRing_subcoverHom O u r (DirectSum.of (Grade O u) 0 _) =
    DirectSum.of (NewGrade O u r) 0 _
  rw [actualZariskiLineSectionRing_subcoverHom_of]
  rfl

private abbrev restrictRing {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

variable (diag : ∀ i, restrictRing (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
  (cocycle : ∀ i j k,
    let W := O i ⊓ (O j ⊓ O k)
    restrictRing (show W ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (u i j) * restrictRing (show W ≤ O j ⊓ O k from inf_le_right) (u j k) =
    restrictRing (show W ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (u i k))

include diag in
private theorem powerDiag (d : ℕ) (i : ι) :
    restrictRing (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i ^ d) = 1 := by
  rw [map_pow, diag i, one_pow]

include cocycle in
private theorem powerCocycle (d : ℕ) (i j k : ι) :
    let W := O i ⊓ (O j ⊓ O k)
    restrictRing (show W ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (u i j ^ d) * restrictRing (show W ≤ O j ⊓ O k from inf_le_right) (u j k ^ d) =
    restrictRing (show W ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (u i k ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow, cocycle i j k]

private def selectPowerIso (h : iSup (selectsOpen O r) = ⊤) (d : ℕ) :
    Grade O u d ≃ₗ[Γ(X, ⊤)] NewGrade O u r d := by
  let E := actualZariskiGluedLine_subcoverIso O (fun i j => u i j ^ d)
    (powerDiag O u diag d) (powerCocycle O u cocycle d) r h
  let e := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op (⊤ : X.Opens))).mapIso
    ((SheafOfModules.forget X.ringCatSheaf).mapIso E)
  exact e.toLinearEquiv

/-- A covering subfamily reads the same actual graded section ring. -/
def actualZariskiLineSectionRing_subcoverIso (h : iSup (selectsOpen O r) = ⊤) :
    actualZariskiLineSectionRing O u ≃+*
      actualZariskiLineSectionRing (selectsOpen O r) (selectsTransition O u r) := by
  let e := DirectSum.congrLinearEquiv (selectPowerIso O u r diag cocycle h)
  refine RingEquiv.ofBijective (actualZariskiLineSectionRing_subcoverHom O u r) ?_
  have he : (actualZariskiLineSectionRing_subcoverHom O u r).toAddMonoidHom =
      e.toLinearMap.toAddMonoidHom := by
    apply DirectSum.addHom_ext (β := Grade O u)
    intro d a
    change actualZariskiLineSectionRing_subcoverHom O u r (DirectSum.of (Grade O u) d a) =
      e (DirectSum.of (Grade O u) d a)
    rw [actualZariskiLineSectionRing_subcoverHom_of]
    simp only [e, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
    rfl
  change Function.Bijective (actualZariskiLineSectionRing_subcoverHom O u r).toAddMonoidHom
  rw [he]
  exact e.bijective

/-- On sections the subcover isomorphism is the map of actual
indexed coefficients. -/
theorem actualZariskiLineSectionRing_subcoverIso_apply (h : iSup (selectsOpen O r) = ⊤)
    (a : actualZariskiLineSectionRing O u) :
    actualZariskiLineSectionRing_subcoverIso O u r diag cocycle h a =
      actualZariskiLineSectionRing_subcoverHom O u r a := rfl

/-- A covering subfamily neither creates nor loses a homogeneous degree. -/
theorem actualZariskiLineSectionRing_subcoverIso_mem_grade
    (h : iSup (selectsOpen O r) = ⊤) (d : ℕ) (x : actualZariskiLineSectionRing O u) :
    actualZariskiLineSectionRing_subcoverIso O u r diag cocycle h x ∈
      actualZariskiLineSectionRing_grade (selectsOpen O r) (selectsTransition O u r) d ↔
    x ∈ actualZariskiLineSectionRing_grade O u d := by
  let E := actualZariskiLineSectionRing_subcoverIso O u r diag cocycle h
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := (selectPowerIso O u r diag cocycle h d).surjective b
    have ha' : actualZariskiLinePowerSections_subcover O u r d a = b := ha
    refine ⟨a, E.injective ?_⟩
    change actualZariskiLineSectionRing_subcoverHom O u r (DirectSum.of (Grade O u) d a) = E x
    rw [actualZariskiLineSectionRing_subcoverHom_of, ha']
    exact hb
  · rintro ⟨a, rfl⟩
    exact ⟨actualZariskiLinePowerSections_subcover O u r d a,
      (actualZariskiLineSectionRing_subcoverHom_of O u r d a).symm⟩

/-- The actual homogeneous power is read isomorphically on a covering subfamily. -/
def actualZariskiLinePowerSections_subcoverIso (h : iSup (selectsOpen O r) = ⊤) (d : ℕ) :
    Grade O u d ≃ₗ[Γ(X, ⊤)] NewGrade O u r d :=
  selectPowerIso O u r diag cocycle h d

/-- The section comparison keeps the original coefficient on each selected chart. -/
theorem actualZariskiLinePowerSections_subcoverIso_apply
    (h : iSup (selectsOpen O r) = ⊤) (d : ℕ) (a : Grade O u d) :
    actualZariskiLinePowerSections_subcoverIso O u r diag cocycle h d a =
      actualZariskiLinePowerSections_subcover O u r d a := rfl

/-- The subfamily restriction selects the original coefficient of the corresponding chart. -/
theorem actualZariskiLinePowerSections_subcover_coefficient (d : ℕ) (a : Grade O u d) (i : κ) :
    (actualZariskiLinePowerSections_subcover O u r d a).val i = a.val (r i) := rfl

end WP.AlgebraicGeometry
