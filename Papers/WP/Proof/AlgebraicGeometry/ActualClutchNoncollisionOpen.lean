import Papers.WP.Proof.AlgebraicGeometry.ActualClutchConormalOverOpen

/-! Two distinct field-valued sections avoid the same closed image after evaluation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

variable {K : Type} [Field K]

theorem avoid_mark (q : Y ⟶ S) [IsSeparated q] (s r : S ⟶ Y)
    (hs : s ≫ q = 𝟙 _) (hr : r ≫ q = 𝟙 _) (x : pt K ⟶ S)
    (h : x ≫ s ≠ x ≫ r) (w : pt K) : r (x w) ∉ Set.range s := by
  rintro ⟨z,hz⟩
  obtain ⟨a,_,_⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback s (x ≫ r)) z w hz
  let u := pullback.snd s (x ≫ r)
  let v := pullback.fst s (x ≫ r)
  let _ : Surjective u := ⟨fun y => ⟨a,Subsingleton.elim _ y⟩⟩
  have he : v ≫ s = u ≫ x ≫ r := pullback.condition
  have hb : v = u ≫ x := by
    simpa only [Category.assoc,hs,hr,Category.comp_id] using congrArg (· ≫ q) he
  apply h
  apply ext_of_isDominant_of_isSeparated q (by rw [Category.assoc,Category.assoc,hs,hr]) u
  rw [← Category.assoc,← hb,he]

theorem Drop.nonzero {A : StableMarkedCurveFamily S g (n + 1)} (D : Drop A)
    [IsReduced D.old.prestable.curve] (h : D.AwayImage) (i : Fin n) (x : pt K ⟶ S)
    (hx : x ≫ A.prestable.marks 0 ≫ D.c ≠ x ≫ D.old.prestable.marks i) :
    IsIso ((P x).map (conormalMap (D.old.prestable.marks i) (A.prestable.marks i.succ)
      D.c (𝟙 _) ((D.marks i).trans (Category.id_comp _).symm))) := by
  let s := A.prestable.marks 0 ≫ D.c
  let q := D.old.prestable.projection
  let _ : IsProper q := D.old.prestable.proper
  have hs : s ≫ q = 𝟙 _ := by
    unfold s q
    rw [Category.assoc,D.over_base,A.prestable.section_eq]
  let _ : IsClosedImmersion s := by
    let _ : IsClosedImmersion (s ≫ q) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp s q
  let B : D.old.prestable.curve.Opens :=
    ⟨(Set.range s)ᶜ,s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let _ : IsIso (D.c ∣_ B) := D.unchanged h B (fun _ hy => hy)
  let _ := stableMarked_section_isClosedImmersion A i.succ
  let _ := stableMarked_section_isClosedImmersion D.old i
  exact conormal_over_open _ _ D.c (D.marks i) B x
    (avoid_mark q s _ hs (D.old.prestable.section_eq i) x hx)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
