import Papers.WP.Proof.AlgebraicGeometry.ActualContractionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjSupportComplement

/-! The actual contraction is unchanged off the original marked support, including after base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A Cartesian chart that is unchanged by the contraction has singleton point fibres. -/
theorem actualContraction_eq_of_chart_iso {E X A Q : Scheme.{0}}
    {c : E ⟶ X} {a : A ⟶ X} {j : Q ⟶ E} {k : Q ⟶ A}
    (H : IsPullback j k c a) [IsIso k] (x y : E) (z : A)
    (hx : c x = a z) (hy : c y = a z) : x = y := by
  obtain ⟨u, hu₁, hu₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := a) x z hx
  obtain ⟨v, hv₁, hv₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := a) y z hy
  let e := H.isoPullback
  have h (w : ↥(pullback c a)) : k (e.inv w) = pullback.snd c a w :=
    congrArg (fun l : pullback c a ⟶ A => l w) H.isoPullback_inv_snd
  have h' (w : ↥(pullback c a)) : j (e.inv w) = pullback.fst c a w :=
    congrArg (fun l : pullback c a ⟶ E => l w) H.isoPullback_inv_fst
  have hUV : e.inv u = e.inv v := (k.isOpenEmbedding.injective) ((h u).trans (hu₂.trans (hv₂.symm.trans (h v).symm)))
  exact hu₁.symm.trans ((h' u).symm.trans ((congrArg j hUV).trans ((h' v).trans hv₁)))

variable {X Y T : Scheme.{0}} [IsLocallyNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (f : X ⟶ Y)
  (t : T ⟶ Y)

private abbrev c := actualIdealDualRelativeProj_toBase I
private abbrev φBase := actualContractionBaseChange (c I) f t

/-- After arbitrary base change, the original contraction is an isomorphism
on the whole inverse image of the original marked support complement. -/
theorem actualIdealDualContraction_baseComplement_isIso :
    IsIso (φBase I f t ∣_ (pullback.fst f t ⁻¹ᵁ markingSupportComplement I)) := by
  let U := markingSupportComplement I
  let n := pullback.fst f t
  let w := pullback.fst (c I ≫ f) t
  let H := (actualContractionBaseChange_isPullback (c I) f t).flip
  let H' := (isPullback_morphismRestrict (c I) U).flip
  have hi : IsIso (pullback.snd (c I) U.ι) := actualIdealDualRelativeProj_offSupport_isIso I
  let : IsIso ((c I ∣_ U)) := by
    have h := H'.isoPullback_hom_snd
    exact h ▸ inferInstanceAs (IsIso (H'.isoPullback.hom ≫ pullback.snd (c I) U.ι))
  have hOpen : φBase I f t ⁻¹ᵁ (n ⁻¹ᵁ U) =
      φBase I f t ⁻¹ᵁ (n ⁻¹ᵁ U) ⊓ w ⁻¹ᵁ (c I ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, H.w, inf_idem]
  have hSquare := Scheme.Hom.isPullback_resLE H (UT := c I ⁻¹ᵁ U) (UX := n ⁻¹ᵁ U) le_rfl le_rfl hOpen
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at hSquare
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) hSquare.flip inferInstance

/-- A point over the original marked ideal-sheaf complement has singleton
contraction fibre after any base change. -/
theorem actualIdealDualContraction_baseChange_eq_off_support
    (x y : ↥(pullback (c I ≫ f) t)) (h : φBase I f t x = φBase I f t y)
    (hSupp : pullback.fst f t (φBase I f t x) ∉ (I.support : Set X)) : x = y := by
  let O : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  obtain ⟨U, hU, hxU, hUO⟩ := exists_isAffineOpen_mem_and_subset (U := O) hSupp
  let V : X.affineOpens := ⟨U, hU⟩
  let a := hU.fromSpec
  let a' := actualContractionBaseChange a f t
  let b := pullback.fst (a ≫ f) t
  have hDisj : Disjoint (I.support : Set X) (V.val : Set X) :=
    Set.disjoint_left.mpr fun _ hLeft hRight => hUO hRight hLeft
  let : IsIso (pullback.snd (c I) a) := actualIdealDualRelativeProj_offSupportChart_isIso I V hDisj
  have hAt : pullback.fst f t (φBase I f t x) ∈ Set.range a := by rwa [hU.range_fromSpec]
  obtain ⟨r, hr⟩ := hAt
  let hCart := actualContractionBaseChange_isPullback a f t
  obtain ⟨z', _, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := pullback.fst f t)
    r (φBase I f t x) hr
  let z := hCart.isoPullback.inv z'
  have hz : a' z = φBase I f t x := by
    change (hCart.isoPullback.inv ≫ a') z' = _
    rw [hCart.isoPullback_inv_snd]
    exact hz'
  obtain ⟨j, hj⟩ := actualContractionBaseChange_chart_isPullback (c I) f t
    (IsPullback.of_hasPullback (c I) a)
    (IsPullback.of_hasPullback (pullback.snd (c I) a) b)
    (actualContractionBaseChange_fst a f t).symm
  exact actualContraction_eq_of_chart_iso hj x y z hz.symm (h.symm.trans hz.symm)

section Field

variable {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Y)

private abbrev φ := actualContractionBaseChange (c I) f t

/-- The actual field contraction is an isomorphism off the original mark. -/
theorem actualIdealDualContraction_fieldComplement_isIso :
    IsIso (φ I f t ∣_ (pullback.fst f t ⁻¹ᵁ markingSupportComplement I)) :=
  actualIdealDualContraction_baseComplement_isIso I f t

/-- An unmarked point in an actual field fibre has singleton contraction fibre. -/
theorem actualIdealDualContraction_fibre_eq_off_support
    (x y : ↥(pullback (c I ≫ f) t)) (h : φ I f t x = φ I f t y)
    (hSupp : pullback.fst f t (φ I f t x) ∉ (I.support : Set X)) : x = y :=
  actualIdealDualContraction_baseChange_eq_off_support I f t x y h hSupp

end Field

end WP.AlgebraicGeometry.MarkedCurves
