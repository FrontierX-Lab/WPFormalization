import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkAffineLift
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalLineFlat

/-! The actual canonical marking glued over its original affine line charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X]
variable [IsAffineHom (pullback.diagonal (terminal.from X))]
variable (j : Y ⟶ X) [IsClosedImmersion j]

private abbrev A (U : X.affineOpens) := Γ(X, U.val)
private abbrev I (U : X.affineOpens) := j.ker.ideal U
private abbrev Line (U : X.affineOpens) :=
  IdealDualCoefficientCokernel (I j U) ≃ₗ[A U ⧸ I j U] A U ⧸ I j U

omit [IsAffineHom (pullback.diagonal (terminal.from X))] [IsClosedImmersion j] in
private def markLineRestrict {U V : X.affineOpens} (h : V ≤ U) (e : Line j U) : Line j V := by
  let h' : V.val ≤ U.val := h
  let φ : A U ⟶ A V := X.presheaf.map (homOfLE h').op
  let : Algebra (A U) (A V) := φ.hom.toAlgebra
  let : IsOpenImmersion (Spec.map φ) :=
    affineOpenCoefficientRestriction_isOpenImmersion (U := U.val) (V := V.val) U.property V.property h'
  have hf : Flat (Spec.map φ) := inferInstance
  let : Module.Flat (A U) (A V) := (HasRingHomProperty.Spec_iff (P := @Flat) (φ := φ)).mp hf
  have : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : Module.FinitePresentation (A U) (I j U) := Module.finitePresentation_of_finite _ _
  have hI : (I j U).map (algebraMap (A U) (A V)) = I j V := j.ker.map_ideal h
  change IdealDualCoefficientCokernel (I j V) ≃ₗ[A V ⧸ I j V] A V ⧸ I j V
  rw [← hI]
  exact idealDualCanonicalLineFlat (I j U) (A V) e

omit [IsAffineHom (pullback.diagonal (terminal.from X))] [IsClosedImmersion j] in
/-- A trivialization of the original quotient line restricts to any smaller affine open. -/
def actualClosedMarkLineRestrict {U V : X.affineOpens} (h : V ≤ U) (e : Line j U) : Line j V :=
  markLineRestrict j h e

variable {M : Type} (U : M → X.affineOpens)
  (hU : ∀ y : Y, ∃ i, j y ∈ (U i).val)
  (E : ∀ i, Line j (U i))

private def markingCover : Y.OpenCover :=
  Scheme.Cover.mkOfCovers M (fun i => (j ⁻¹ᵁ (U i).val).toScheme)
    (fun i => (j ⁻¹ᵁ (U i).val).ι)
    (by
      intro y
      obtain ⟨i, hi⟩ := hU y
      exact ⟨i, ⟨⟨y, hi⟩, rfl⟩⟩)
    (fun _ => inferInstance)

private def localMarkLift (V : X.affineOpens) (e : Line j V) :
    (j ⁻¹ᵁ V.val).toScheme ⟶ actualIdealDualRelativeProj j.ker :=
  actualClosedMarkToAffineProj j V e ≫ colimit.ι (actualAffineIdealDualProjDiagram j.ker) V

private theorem localMarkLift_naturality {U₀ V₀ : X.affineOpens} (h : V₀ ≤ U₀)
    (e : Line j U₀) (f : Line j V₀) :
    Y.homOfLE (j.preimage_mono h) ≫ localMarkLift j U₀ e = localMarkLift j V₀ f := by
  rw [localMarkLift, localMarkLift, ← Category.assoc, ← actualClosedMarkToAffineProj_naturality j h e f,
    Category.assoc]
  exact congrArg (actualClosedMarkToAffineProj j V₀ f ≫ ·)
    (colimit.w (actualAffineIdealDualProjDiagram j.ker) (homOfLE h))

private theorem markingCover_compatible (i k : M) :
    pullback.fst ((markingCover j U hU).f i) ((markingCover j U hU).f k) ≫ localMarkLift j (U i) (E i) =
      pullback.snd _ _ ≫ localMarkLift j (U k) (E k) := by
  let V : X.affineOpens := ⟨(U i).val ⊓ (U k).val, (U i).property.inf (U k).property⟩
  let a : V ≤ U i := show V.val ≤ (U i).val from inf_le_left
  let b : V ≤ U k := show V.val ≤ (U k).val from inf_le_right
  let h : IsPullback (Y.homOfLE (j.preimage_mono a)) (Y.homOfLE (j.preimage_mono b))
      ((markingCover j U hU).f i) ((markingCover j U hU).f k) :=
    isPullback_opens_inf (j ⁻¹ᵁ (U i).val) (j ⁻¹ᵁ (U k).val)
  let e := markLineRestrict j a (E i)
  apply (cancel_epi h.isoPullback.hom).mp
  rw [← Category.assoc, ← Category.assoc h.isoPullback.hom, h.isoPullback_hom_fst,
    h.isoPullback_hom_snd, localMarkLift_naturality j a _ e, localMarkLift_naturality j b _ e]

/-- Affine line charts of the original closed marking glue to one actual new mark
on the global projectivization. -/
def actualClosedMarkGlobalLift : Y ⟶ actualIdealDualRelativeProj j.ker :=
  (markingCover j U hU).glueMorphisms (fun i => localMarkLift j (U i) (E i))
    (markingCover_compatible j U hU E)

/-- The new global mark contracts to the true original marking. -/
theorem actualClosedMarkGlobalLift_contracts :
    actualClosedMarkGlobalLift j U hU E ≫ actualIdealDualRelativeProj_toBase j.ker = j := by
  apply (markingCover j U hU).hom_ext
  intro i
  have hi : (markingCover j U hU).f i ≫ actualClosedMarkGlobalLift j U hU E =
      localMarkLift j (U i) (E i) :=
    (markingCover j U hU).ι_glueMorphisms _ _ i
  rw [← Category.assoc, hi, localMarkLift, Category.assoc,
    (actualIdealDualRelativeProj_chart_isPullback j.ker (U i)).w]
  exact actualClosedMarkToAffineProj_contracts j (U i) (E i)

/-- The actual global marking restricts to the canonical affine marking on
any original affine line chart, independent of the covering used to glue it. -/
theorem actualClosedMarkGlobalLift_restrict (V : X.affineOpens) (e : Line j V) :
    (j ⁻¹ᵁ V.val).ι ≫ actualClosedMarkGlobalLift j U hU E =
      actualClosedMarkToAffineProj j V e ≫ colimit.ι (actualAffineIdealDualProjDiagram j.ker) V := by
  let U' : M ⊕ PUnit → X.affineOpens := Sum.elim U (fun _ => V)
  let e' : ∀ k, Line j (U' k) := fun k => Sum.rec (motive := fun k => Line j (U' k)) E (fun _ => e) k
  have hU' (y : Y) : ∃ i, j y ∈ (U' i).val := by
    obtain ⟨i, hi⟩ := hU y
    exact ⟨Sum.inl i, hi⟩
  let H := actualClosedMarkGlobalLift j U' hU' e'
  have hEq : actualClosedMarkGlobalLift j U hU E = H := by
    apply (markingCover j U hU).hom_ext
    intro i
    have h₁ : (markingCover j U hU).f i ≫ actualClosedMarkGlobalLift j U hU E =
        localMarkLift j (U i) (E i) := (markingCover j U hU).ι_glueMorphisms _ _ i
    have h₂ : (markingCover j U' hU').f (Sum.inl i) ≫ H =
        localMarkLift j (U' (Sum.inl i)) (e' (Sum.inl i)) :=
      (markingCover j U' hU').ι_glueMorphisms _ _ (Sum.inl i)
    exact h₁.trans h₂.symm
  rw [hEq]
  exact (markingCover j U' hU').ι_glueMorphisms _ _ (Sum.inr PUnit.unit)

/-- Changing the affine line cover does not change the actual scheme morphism
which marks the original projectivization. -/
theorem actualClosedMarkGlobalLift_independent {N : Type} (V : N → X.affineOpens)
    (hV : ∀ y : Y, ∃ i, j y ∈ (V i).val) (E' : ∀ i, Line j (V i)) :
    actualClosedMarkGlobalLift j U hU E = actualClosedMarkGlobalLift j V hV E' := by
  apply (markingCover j U hU).hom_ext
  intro i
  change (j ⁻¹ᵁ (U i).val).ι ≫ actualClosedMarkGlobalLift j U hU E =
    (j ⁻¹ᵁ (U i).val).ι ≫ actualClosedMarkGlobalLift j V hV E'
  rw [actualClosedMarkGlobalLift_restrict j U hU E (U i) (E i),
    actualClosedMarkGlobalLift_restrict j V hV E' (U i) (E i)]

end WP.AlgebraicGeometry.MarkedCurves
