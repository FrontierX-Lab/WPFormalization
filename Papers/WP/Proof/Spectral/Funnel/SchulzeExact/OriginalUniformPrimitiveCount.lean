import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPrimitiveDeckCodes
import Papers.WP.Proof.Geometry.NativePrimitiveCount.BallPacking
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalFamily

/-! Counting the original unoriented primitive classes over the full
nonnegative-waist source family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (s : ℝ≥0)

private def originalPrimitiveDeck [IsCancelSMul (sourceGroup s) ℍ]
    (c : Classes.Primitive (sourceGroup s)) : sourceGroup s :=
  (deckEquiv (sourceGroup s)).symm (Classes.representative (sourceGroup s) c).deck

private theorem originalPrimitiveDeck_eq [IsCancelSMul (sourceGroup s) ℍ]
    (c : Classes.Primitive (sourceGroup s)) :
    deckEquiv (sourceGroup s) (originalPrimitiveDeck s c) =
      (Classes.representative (sourceGroup s) c).deck :=
  (deckEquiv (sourceGroup s)).apply_symm_apply _

private theorem class_eq_of_deck_conj [IsCancelSMul (sourceGroup s) ℍ]
    {c d : Classes.Primitive (sourceGroup s)}
    (h : IsConj (originalPrimitiveDeck s c) (originalPrimitiveDeck s d)) : c = d := by
  obtain ⟨b,hb⟩ := isConj_iff.mp ((deckEquiv (sourceGroup s)).toMonoidHom.map_isConj h)
  simp only [MulEquiv.coe_toMonoidHom, originalPrimitiveDeck_eq] at hb
  calc
    c = Classes.classOf (sourceGroup s) (Classes.representative (sourceGroup s) c) :=
      (Classes.class_representative (sourceGroup s) c).symm
    _ = Classes.classOf (sourceGroup s) (Classes.representative (sourceGroup s) d) :=
      (Classes.class_eq_iff (sourceGroup s) _ _).mpr ⟨b,Or.inl hb.symm⟩
    _ = d := Classes.class_representative (sourceGroup s) d

private def exceptionalUnitClasses [IsCancelSMul (sourceGroup s) ℍ] :
    Set (Classes.Primitive (sourceGroup s)) :=
  {c | ∃ b : Bool, IsConj (originalPrimitiveDeck s c) (originalUnitBlock s b)}

private theorem exceptionalUnitClasses_card [IsCancelSMul (sourceGroup s) ℍ] :
    (exceptionalUnitClasses s).Finite ∧ Nat.card (exceptionalUnitClasses s) ≤ 2 := by
  let E := exceptionalUnitClasses s
  let f (c : E) : Bool := Classical.choose c.property
  have hf : Function.Injective f := by
    intro c d he
    have hc := Classical.choose_spec c.property
    have hd := Classical.choose_spec d.property
    change IsConj (originalPrimitiveDeck s c.val) (originalUnitBlock s (f c)) at hc
    change IsConj (originalPrimitiveDeck s d.val) (originalUnitBlock s (f d)) at hd
    rw [he] at hc
    exact Subtype.ext (class_eq_of_deck_conj s (hc.trans hd.symm))
  let : Finite E := Finite.of_injective f hf
  refine ⟨Set.finite_coe_iff.mp inferInstance, ?_⟩
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by simp [Nat.card_eq_fintype_card])

private theorem original_class_meets_ball_or_exception {R : ℝ} (hR : CompactOrbitSectorRadius R)
    [DiscreteTopology (sourceGroup s)] [IsCancelSMul (sourceGroup s) ℍ]
    (c : Classes.Primitive (sourceGroup s)) :
    (Classes.trace (sourceGroup s) c ∩
      closedBall (OrbitSurface.projection (sourceGroup s) UpperHalfPlane.I) R).Nonempty ∨
      c ∈ exceptionalUnitClasses s := by
  let Γ := sourceGroup s
  let u := Classes.representative Γ c
  let g := originalPrimitiveDeck s c
  have hDeck : deckEquiv Γ g = u.deck := originalPrimitiveDeck_eq s c
  have hg := representedAxis_hyperbolic Γ u g hDeck.symm
  have hPrim : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g := by
    intro a m hm he
    apply u.primitive (deckEquiv Γ a) m hm
    rw [← map_pow, he, hDeck]
  rcases conjugate_original_axis_or_unit_block hR s g hg hPrim with ⟨k,hk,hAxis⟩ | hEx
  · left
    obtain ⟨hHyper,hInter⟩ := hAxis
    obtain ⟨b,hConj⟩ := isConj_iff.mp hk
    have hMove (t : ℝ) : g.val • u.axis t = u.axis (t + u.period) := by
      have h := u.translates t
      rw [← hDeck, deckEquiv_apply] at h
      exact h
    have hImage := Axial.Uniqueness.Quotient.projected_range_eq_of_conjugate
      Γ g k b hg u.axis (hyperbolicAxis k.val hHyper)
      u.isometry (isometry_hyperbolicAxis k.val hHyper) u.period (translationLength k.val)
      u.period_pos (translationLength_pos k.val hHyper) hMove
      (hyperbolicAxis_translates k.val hHyper) hConj.symm
    obtain ⟨z,hz,hBall⟩ := hInter
    refine ⟨OrbitSurface.projection Γ z, ?_, ?_⟩
    · change OrbitSurface.projection Γ z ∈ OrbitSurface.projection Γ '' range u.axis
      rw [hImage]
      exact ⟨z,hz,rfl⟩
    · rw [← OrbitSurface.image_closedBall_projection]
      exact ⟨z,hBall,rfl⟩
  · exact Or.inr hEx

/-- The exact original primitive count admits a uniform constant on the
entire original nonnegative-waist family. -/
theorem uniform_original_primitive_count : LocalPrimitiveCountTarget := by
  obtain ⟨R,hNonneg,hR⟩ := exists_compactOrbitSectorRadius
  obtain ⟨ρ,hρ,hSep⟩ := sourceGroup_uniform_base_displacement
  let A := Real.exp (2 * R + ρ) / (Real.cosh ρ - 1)
  have hA : 0 < A := div_pos (Real.exp_pos _)
    (sub_pos.mpr (Real.one_lt_cosh.mpr hρ.ne'))
  refine fun s₀ => ⟨univ,isOpen_univ,mem_univ s₀,A + 2,by positivity,?_⟩
  intro s _ r hr
  let Γ := sourceGroup s
  let : DiscreteTopology Γ := literalNormalSourceFamily.discrete s
  let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free s
  let S := {c : Classes.Primitive Γ | Classes.length Γ c ≤ r}
  let G := {c : Classes.Primitive Γ | Classes.length Γ c ≤ r ∧
    (Classes.trace Γ c ∩ closedBall (OrbitSurface.projection Γ UpperHalfPlane.I) R).Nonempty}
  let E := exceptionalUnitClasses s
  have hG : G.Finite ∧ (Nat.card G : ℝ) ≤ A * Real.exp r :=
    FreeLoops.primitive_count_meeting_ball Γ UpperHalfPlane.I ρ r R hρ hr.le hNonneg (hSep s)
  have hE : E.Finite ∧ Nat.card E ≤ 2 := exceptionalUnitClasses_card s
  have hSub : S ⊆ G ∪ E := by
    intro c hc
    rcases original_class_meets_ball_or_exception s hR c with h | h
    · exact Or.inl ⟨hc,h⟩
    · exact Or.inr h
  have hNat : Nat.card S ≤ Nat.card G + 2 := by
    simp only [Nat.card_coe_set_eq] at hE ⊢
    exact (ncard_le_ncard hSub (hG.1.union hE.1)).trans
      ((ncard_union_le G E).trans (Nat.add_le_add_left hE.2 _))
  have hReal : (Nat.card S : ℝ) ≤ (Nat.card G : ℝ) + 2 := by exact_mod_cast hNat
  refine ⟨(hG.1.union hE.1).subset hSub, ?_⟩
  change (Nat.card S : ℝ) ≤ _
  have hTwo : (2 : ℝ) ≤ 2 * Real.exp r := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_exp_iff.mpr hr.le) (show (0 : ℝ) ≤ 2 from zero_le_two)
  calc
    _ ≤ A * Real.exp r + 2 := hReal.trans (add_le_add hG.2 (show (2 : ℝ) ≤ 2 from le_rfl))
    _ ≤ A * Real.exp r + 2 * Real.exp r :=
      add_le_add le_rfl hTwo
    _ = (A + 2) * Real.exp r := by ring

end WP.V5.Spectral.SchulzeExact
