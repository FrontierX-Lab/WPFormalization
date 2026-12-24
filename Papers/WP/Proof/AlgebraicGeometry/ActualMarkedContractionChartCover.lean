import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNodalCommonMarkedAffineAtClosedFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualCommonNodalCanonicalMarkSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSmoothProjUnchangedAt
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSectionClosedFibreChart
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedAffineOpenProperty

/-! Marked node comparison charts for every point of the original coefficient base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [X.IsSeparated]
  (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ]

private abbrev c := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := c σ ≫ f
private abbrev A (U : X.affineOpens) := Γ(X, U.val)
private abbrev I (U : X.affineOpens) := σ.ker.ideal U
private abbrev E := actualIdealDualRelativeProj σ.ker

/-- Either the original marking has an unchanged affine chart, or it is
covered by the same actual Cartesian marked nodal comparison. -/
def ActualMarkedContractionChartAt (mark : Y ⟶ E σ) (y : Y) : Prop :=
  (∃ U : X.affineOpens, σ y ∈ U.val ∧ IsIso (pullback.snd (c σ) U.property.fromSpec)) ∨
    ∃ (B : Type) (_ : CommRing B) (u w : B) (v : Spec (CommRingCat.of B) ⟶ Y),
      y ∈ Set.range v ∧ Nonempty (ActualCommonNodalMarkedProjComparison (c σ) f mark u w v)

omit [IsClosedImmersion σ] in
/-- The actual marked comparison condition is open on the original base. -/
theorem actualMarkedContraction_chartAt_isOpen (mark : Y ⟶ E σ) :
    IsOpen { y | ActualMarkedContractionChartAt f σ mark y } := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rcases hy with ⟨U, hU, hIso⟩ | ⟨B, _, u, w, v, hv, ⟨D⟩⟩
  · refine ⟨σ ⁻¹' U.val, ?_, U.val.isOpen.preimage σ.continuous, hU⟩
    intro x hx
    exact Or.inl ⟨U, hx, hIso⟩
  · let : Etale v := D.baseEtale
    have hV : IsOpen (Set.range v) := by
      rw [← Set.image_univ]
      exact v.isOpenMap _ isOpen_univ
    exact ⟨Set.range v, fun x hx => Or.inr ⟨B, _, u, w, v, hx, ⟨D⟩⟩, hV, hv⟩

/-- The original marked node charts, along with the unchanged smooth charts,
cover every point of the actual base of the original global contraction. -/
theorem actualMarkedContraction_chartAt
    [IsLocallyNoetherian Y] [Y.IsSeparated] [Flat f] [LocallyOfFiniteType f]
    (hσ : σ ≫ f = 𝟙 Y) (mark : Y ⟶ E σ)
    (hContract : mark ≫ c σ = σ)
    (hNodal : ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f t))
    (hLine : ∀ y : Y, ∃ U : X.affineOpens, σ y ∈ U.val ∧
      Nonempty (IdealDualCoefficientCokernel (I σ U) ≃ₗ[A U ⧸ I σ U] A U ⧸ I σ U))
    (hMark : ∀ (U : X.affineOpens) (e : IdealDualCoefficientCokernel (I σ U) ≃ₗ[A U ⧸ I σ U] A U ⧸ I σ U),
      (σ ⁻¹ᵁ U.val).ι ≫ mark =
        actualClosedMarkToAffineProj σ U e ≫ colimit.ι (actualAffineIdealDualProjDiagram σ.ker) U)
    (y : Y) :
    ActualMarkedContractionChartAt f σ mark y := by
  let Z : Y.Opens := ⟨_, actualMarkedContraction_chartAt_isOpen f σ mark⟩
  apply actual_mem_open_of_closedAffineBase Z _ y
  intro R v _ x hx
  let y₀ := v x
  let z := mark y₀
  have hz : q f σ z = y₀ := by
    change (mark ≫ c σ ≫ f) y₀ = y₀
    rw [← Category.assoc, hContract, hσ]
    rfl
  have hc : c σ z = σ y₀ := congrArg (fun g : Y ⟶ X => g y₀) hContract
  obtain ⟨r, hr, hr'⟩ := Scheme.Pullback.exists_preimage_pullback (f := q f σ) (g := v) z x hz
  have hrm : ((pullback.snd (q f σ) v) r).asIdeal.IsMaximal := hr' ▸ hx
  obtain ⟨O, hO, ⟨eO⟩⟩ := hLine y₀
  have hSupp : c σ (pullback.fst (q f σ) v r) ∈ (σ.ker.support : Set X) := by
    rw [hr, hc, Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq]
    exact ⟨y₀, rfl⟩
  have ho : c σ (pullback.fst (q f σ) v r) ∈ O.val := by rwa [hr, hc]
  obtain ⟨U, hU, m, hm, x₀, hPoint, hOld, hType, hSub⟩ :=
    actualOriginalSection_closedFibreChart_subordinate f σ hσ hNodal v r hrm hSupp O.val ho
  let : m.IsMaximal := hm
  let hW := U.property.preimage σ
  let s : Spec Γ(Y, σ ⁻¹ᵁ U.val) := ⟨m, inferInstance⟩
  have hOld' : c σ z = σ (hW.fromSpec s) := by rwa [hr] at hOld
  have hy : hW.fromSpec s = y₀ := σ.isClosedEmbedding.injective (hOld'.symm.trans hc)
  rcases hType with hSmooth | hNode
  · obtain ⟨V, hV, hIso⟩ :=
      actualOriginalSmoothProj_unchangedAffineAtClosedFibre f σ hσ U hU m x₀ hSmooth hPoint z hOld'
    exact Or.inl ⟨V, hc ▸ hV, hIso⟩
  · obtain ⟨B, _, ρ, t, T, _, _, u, w, α, β, δ, hρ, ht, hα, hβ, hGround, hRead, hJ, hDelta, hKer⟩ :=
      actualOriginalNodalCommonMarkedAffineAtClosedFibre f σ hσ U hU m x₀ (Classical.choice hNode) hPoint
    let : IsNoetherianRing Γ(Y, σ ⁻¹ᵁ U.val) := IsLocallyNoetherian.component_noetherian ⟨_, hW⟩
    let : Algebra Γ(Y, σ ⁻¹ᵁ U.val) B := ρ.toAlgebra
    let : Algebra.Etale Γ(Y, σ ⁻¹ᵁ U.val) B := hρ
    let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing Γ(Y, σ ⁻¹ᵁ U.val) B
    let e := actualClosedMarkLineRestrict σ (show U ≤ O from hSub) eO
    let v' := Spec.map (CommRingCat.ofHom ρ) ≫ hW.fromSpec
    have hv' : v' t = y₀ := by
      change hW.fromSpec ((Spec.map (CommRingCat.ofHom ρ)) t) = _
      rwa [ht]
    exact Or.inr ⟨B, _, u, w, v', ⟨t, hv'⟩,
      actualCommonNodalCanonicalMark_comparison f σ U hU mark e (hMark U e)
        u w ρ hρ α hα β hβ δ hGround hRead hJ hDelta hKer⟩

end WP.AlgebraicGeometry.MarkedCurves
