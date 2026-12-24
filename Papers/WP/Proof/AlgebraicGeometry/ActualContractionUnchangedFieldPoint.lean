import Papers.WP.Proof.AlgebraicGeometry.ActualContractionFieldComplement
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Unchanged rational points of the actual field contraction have a trivial fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Pulling the unchanged chart to the actual field fibre preserves uniqueness
of the contraction fibre above each point on that chart. -/
theorem actualContraction_fibre_eq_of_original_unchangedChart {E X Y A : Scheme.{0}}
    (c : E ⟶ X) (f : X ⟶ Y) (a : A ⟶ X) [IsIso (pullback.snd c a)]
    {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Y)
    (x y : ↥(pullback (c ≫ f) t))
    (h : actualContractionBaseChange c f t x = actualContractionBaseChange c f t y)
    (hRange : pullback.fst f t (actualContractionBaseChange c f t x) ∈ Set.range a) : x = y := by
  let C := actualContractionBaseChange c f t
  let a' := actualContractionBaseChange a f t
  let b := pullback.fst (a ≫ f) t
  obtain ⟨r, hr⟩ := hRange
  let hCart := actualContractionBaseChange_isPullback a f t
  obtain ⟨z', _, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := a) (g := pullback.fst f t) r (C x) hr
  let z := hCart.isoPullback.inv z'
  have hz : a' z = C x := by
    change (hCart.isoPullback.inv ≫ a') z' = _
    rw [hCart.isoPullback_inv_snd]
    exact hz'
  obtain ⟨j, hj⟩ := actualContractionBaseChange_chart_isPullback c f t
    (IsPullback.of_hasPullback c a) (IsPullback.of_hasPullback (pullback.snd c a) b)
    (actualContractionBaseChange_fst a f t).symm
  exact actualContraction_eq_of_chart_iso hj x y z hz.symm (h.symm.trans hz.symm)

/-- A Cartesian chart over an unchanged open of the standard node has
singleton contraction fibres over its actual points above that open. -/
theorem actualContraction_eq_of_cartesian_punctured {E X A Q : Scheme.{0}}
    {c : E ⟶ X} {a : A ⟶ X} {j : Q ⟶ E} {k : Q ⟶ A} (H : IsPullback j k c a)
    (U : X.Opens) [IsIso (c ∣_ U)] (z : A) (hz : a z ∈ U)
    (x y : Q) (hx : k x = z) (hy : k y = z) : x = y := by
  let V := a ⁻¹ᵁ U
  have hOpen : k ⁻¹ᵁ V = k ⁻¹ᵁ V ⊓ j ⁻¹ᵁ (c ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, H.w, inf_idem]
  have hRestr := Scheme.Hom.isPullback_resLE H.flip (UT := c ⁻¹ᵁ U) (UX := V) le_rfl le_rfl hOpen
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at hRestr
  let : IsIso (k ∣_ V) := MorphismProperty.of_isPullback (P := .isomorphisms _) hRestr.flip inferInstance
  let u : ↥(k ⁻¹ᵁ V).toScheme := ⟨x, by change k x ∈ V; rw [hx]; exact hz⟩
  let v : ↥(k ⁻¹ᵁ V).toScheme := ⟨y, by change k y ∈ V; rw [hy]; exact hz⟩
  have hComp (w : ↥(k ⁻¹ᵁ V).toScheme) :
      V.ι ((k ∣_ V) w) = k ((k ⁻¹ᵁ V).ι w) :=
    congrArg (fun m : (k ⁻¹ᵁ V).toScheme ⟶ A => m w) (morphismRestrict_ι k V)
  have hEq : u = v := (k ∣_ V).isOpenEmbedding.injective
    (V.ι.isOpenEmbedding.injective ((hComp u).trans (hx.trans (hy.symm.trans (hComp v).symm))))
  exact congrArg (k ⁻¹ᵁ V).ι hEq

/-- A Cartesian local chart with a singleton fibre identifies that same
singleton in the actual original contraction. -/
theorem actualContraction_eq_of_chart_singleton {E X A Q : Scheme.{0}}
    {c : E ⟶ X} {a : A ⟶ X} {j : Q ⟶ E} {k : Q ⟶ A}
    (H : IsPullback j k c a) (z : A)
    (hSingle : ∀ u v : Q, k u = z → k v = z → u = v)
    (x y : E) (hx : c x = a z) (hy : c y = a z) : x = y := by
  obtain ⟨u, hu₁, hu₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := a) x z hx
  obtain ⟨v, hv₁, hv₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := a) y z hy
  let e := H.isoPullback
  have h (w : ↥(pullback c a)) : k (e.inv w) = pullback.snd c a w :=
    congrArg (fun l : pullback c a ⟶ A => l w) H.isoPullback_inv_snd
  have h' (w : ↥(pullback c a)) : j (e.inv w) = pullback.fst c a w :=
    congrArg (fun l : pullback c a ⟶ E => l w) H.isoPullback_inv_fst
  exact hu₁.symm.trans ((h' u).symm.trans
    ((congrArg j (hSingle (e.inv u) (e.inv v) ((h u).trans hu₂) ((h v).trans hv₂))).trans ((h' v).trans hv₁)))

/-- A genuine contraction injective on points has trivial automorphism kernel
over the original algebraically closed field on its reduced separated source. -/
theorem actualContraction_rigid_of_injective {E X : Scheme.{0}}
    {K : Type} [Field K] [IsAlgClosed K] [IsReduced E]
    (c : E ⟶ X) (p : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType (c ≫ p)] [IsSeparated (c ≫ p)]
    (hInj : Function.Injective c) (e : E ≅ E) (he : e.hom ≫ c = c) :
    e = Iso.refl _ := by
  apply Iso.ext
  apply ext_of_apply_eq (c ≫ p) (Set.univ : Set E) isOpen_univ.isLocallyClosed dense_univ
  · intro x _ _
    change e.hom x = x
    apply hInj
    exact congrArg (fun u : E ⟶ X => u x) he
  · rw [Iso.refl_hom, Category.id_comp, ← Category.assoc, he]

end WP.AlgebraicGeometry.MarkedCurves
