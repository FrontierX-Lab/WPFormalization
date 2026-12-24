import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineArrow

/-! Gluing the two chart maps and recovering both inverse-image opens and
all coordinate identities on the original schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A ι : Type} [CommRing A]
    {q : X ⟶ Spec (CommRingCat.of A)} {r : Z ⟶ Spec (CommRingCat.of A)}
    {P : Coordinates Z} {Q : Coordinates X} {d : ι → ℕ} {o : ι}
    {B : AffineFrame r P d o} {E : AffineFrame q Q d o}

theorem Coordinates.hom_ext (P : Coordinates Z) {f g : Z ⟶ X}
    (hU : P.U.ι ≫ f = P.U.ι ≫ g) (hV : P.V.ι ≫ f = P.V.ι ≫ g) : f = g := by
  let O : Bool → Z.Opens := fun j => if j then P.V else P.U
  have hO : IsOpenCover O := IsOpenCover.mk (by simpa [iSup_bool_eq, O, sup_comm] using P.cover)
  apply (Z.openCoverOfIsOpenCover O hO).hom_ext
  intro j
  change Bool at j
  cases j
  · exact hU
  · exact hV

private theorem glue (P : Coordinates Z) (a : P.U.toScheme ⟶ X) (b : P.V.toScheme ⟶ X)
    (h : Z.homOfLE (show P.U ⊓ P.V ≤ P.U from inf_le_left) ≫ a =
      Z.homOfLE (show P.U ⊓ P.V ≤ P.V from inf_le_right) ≫ b) :
    ∃ i : Z ⟶ X, P.U.ι ≫ i = a ∧ P.V.ι ≫ i = b := by
  have hMixed : pullback.fst P.U.ι P.V.ι ≫ a = pullback.snd P.U.ι P.V.ι ≫ b := by
    let J := isPullback_opens_inf P.U P.V
    apply (cancel_epi J.isoPullback.hom).mp
    rw [J.isoPullback_hom_fst_assoc, J.isoPullback_hom_snd_assoc]
    exact h
  let O : Bool → Z.Opens := fun j => if j then P.V else P.U
  have hO : IsOpenCover O := IsOpenCover.mk (by simpa [iSup_bool_eq, O, sup_comm] using P.cover)
  let C := Z.openCoverOfIsOpenCover O hO
  let t : ∀ j : Bool, (O j).toScheme ⟶ X | false => a | true => b
  have ht (i j : Bool) : pullback.fst (C.f i) (C.f j) ≫ t i =
      pullback.snd (C.f i) (C.f j) ≫ t j := by
    cases i <;> cases j
    · exact congrArg (· ≫ a) ((cancel_mono P.U.ι).mp pullback.condition)
    · exact hMixed
    · change pullback.fst P.V.ι P.U.ι ≫ b = pullback.snd P.V.ι P.U.ι ≫ a
      apply (cancel_epi (pullbackSymmetry P.U.ι P.V.ι).hom).mp
      rw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      exact hMixed.symm
    · exact congrArg (· ≫ b) ((cancel_mono P.V.ι).mp pullback.condition)
  exact ⟨C.glueMorphisms t ht, C.ι_glueMorphisms t ht false, C.ι_glueMorphisms t ht true⟩

private theorem other_open {U V : Z.Opens} {S T : X.Opens}
    {g : Γ(X, S)} {f : Γ(Z, U)} {i : Z ⟶ X}
    (hC : U ⊔ V = ⊤) (hg : X.basicOpen g = S ⊓ T) (hf : Z.basicOpen f = U ⊓ V)
    (hU : U ≤ i ⁻¹ᵁ S) (hV : V ≤ i ⁻¹ᵁ T) (he : i.appLE S U hU g = f) :
    i ⁻¹ᵁ T = V := by
  have hb := Scheme.basicOpen_appLE i U S hU g
  rw [he, hg, hf, i.preimage_inf, ← inf_assoc, inf_eq_left.mpr hU] at hb
  apply le_antisymm _ hV
  intro z hz
  have hc : z ∈ U ⊔ V := hC.symm ▸ Opens.mem_top z
  exact hc.elim (fun h => (hb.ge (show z ∈ U ⊓ i ⁻¹ᵁ T from ⟨h, hz⟩)).2) id

namespace ChartTransfer

theorem exists_map (H : ChartTransfer B E) : ∃ i : Z ⟶ X, i ≫ q = r ∧ Reduces i B E := by
  obtain ⟨w, hw, hw'⟩ := H.overlap
  have hQ : IsAffineOpen (Q.U ⊓ Q.V) := Q.basicU ▸ Q.affineU.basicOpen Q.g
  have hP : IsAffineOpen (P.U ⊓ P.V) := P.basicU ▸ P.affineU.basicOpen P.g
  have hu := arrow_restrict Q.affineU P.affineU H.u hQ hP inf_le_left inf_le_left w hw
  have hv := arrow_restrict Q.affineV P.affineV H.v hQ hP inf_le_right inf_le_right w hw'
  obtain ⟨i, h₁, h₂⟩ := glue P _ _ (hu.trans hv.symm)
  have hq : i ≫ q = r := by
    apply P.hom_ext
    · rw [← Category.assoc, h₁, arrow_ground _ _ _ q r H.cu]
    · rw [← Category.assoc, h₂, arrow_ground _ _ _ q r H.cv]
  obtain ⟨l, hl⟩ := arrow_read Q.affineU P.affineU H.u i h₁
  obtain ⟨k, hk⟩ := arrow_read Q.affineV P.affineV H.v i h₂
  have hg : i.appLE Q.U P.U l Q.g = P.g := (DFunLike.congr_fun hl _).trans H.ug
  have hf : i.appLE Q.V P.V k Q.f = P.f := (DFunLike.congr_fun hk _).trans H.vf
  have hU := other_open ((sup_comm _ _).trans P.cover) Q.basicV P.basicV k l hf
  have hV := other_open P.cover Q.basicU P.basicU l k hg
  exact ⟨i, hq, ⟨hU, hV, hg, hf⟩, fun j => (DFunLike.congr_fun hl _).trans (H.ux j),
    fun j => (DFunLike.congr_fun hk _).trans (H.vy j)⟩

end ChartTransfer

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
