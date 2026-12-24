import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionProjNodal

/-! An affine étale cover of the original marked family on which its literal
projectivized contraction is either an isomorphism or a standard node expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualContractionCoverRing {B : Type} [CommRing B] (u w : B) : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

/-- The literal expanded node on an original affine étale chart. The ground
map and the Cartesian contraction square are part of the model. -/
structure ActualContractionNodalModel {E X Y A : Scheme.{0}}
    (c : E ⟶ X) (f : X ⟶ Y) (a : A ⟶ X) where
  B : CommRingCat.{0}
  u : B
  w : B
  e : A ⟶ Spec (CommRingCat.of (OriginalRing u w))
  [eEtale : Etale e]
  v : Spec B ⟶ Y
  [vEtale : Etale v]
  ground_eq : a ≫ f = e ≫ relativeAffineNodeProjection (u * w) ≫ v
  j : expandedEtaleChart u w e ⟶ E
  contraction_pullback : IsPullback j (expandedEtaleChart_toOriginal u w e) c a

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Y.IsSeparated]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (f : X ⟶ Y) [IsProper f] [Flat f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y)

private abbrev E := actualIdealDualRelativeProj σ.ker
private abbrev c := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := c σ ≫ f

include hσ in
/-- A genuine affine étale cover of the original curve for the actual
contraction, retaining the original nodal coordinates on each changed chart. -/
theorem actualNodalSectionProj_contraction_affineEtaleCover [Surjective (c σ)]
    (hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f v))
    (x : X) :
    ∃ (A : Scheme.{0}) (a : A ⟶ X) (z : A), a z = x ∧ IsAffine A ∧ Etale a ∧
      (IsIso (pullback.snd (c σ) a) ∨ Nonempty (ActualContractionNodalModel (c σ) f a)) := by
  let : IsProper (c σ) := actualMarkedIdealDualRelativeProj_toBase_isProper σ
  let : IsProper (q f σ) := inferInstanceAs (IsProper (c σ ≫ f))
  let P {Q : Scheme.{0}} (j : Q ⟶ E σ) : Prop :=
    ∃ (A : Scheme.{0}) (a : A ⟶ X) (k : Q ⟶ A), IsAffine A ∧ Etale a ∧ j ≫ c σ = k ≫ a ∧
      (IsIso (pullback.snd (c σ) a) ∨ Nonempty (ActualContractionNodalModel (c σ) f a))
  have hUnchanged (z : E σ) (U : X.affineOpens) (hz : c σ z ∈ U.val)
      (hIso : IsIso (pullback.snd (c σ) U.property.fromSpec)) :
      ∃ (Q : Scheme.{0}) (j : Q ⟶ E σ) (y : Q), j y = z ∧ Flat j ∧ P j := by
    let a := U.property.fromSpec
    let j := pullback.fst (c σ) a
    let k := pullback.snd (c σ) a
    let t := U.property.isoSpec.hom ⟨c σ z, hz⟩
    have ht : a t = c σ z := by
      change U.property.fromSpec (U.property.isoSpec.hom ⟨c σ z, hz⟩) = _
      rw [← Scheme.Hom.comp_apply, U.property.isoSpec_hom_fromSpec]
      rfl
    obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := c σ) (g := a) z t ht.symm
    exact ⟨_, j, y, hy, inferInstance, _, a, k, inferInstance, inferInstance, pullback.condition, Or.inl hIso⟩
  have hCharts := actualPointwiseFlatSourceChartMaps_of_closedAffineBase (q f σ) P (by
    intro B a _ x hx
    let z := pullback.fst (q f σ) a x
    by_cases h : c σ z ∈ (σ.ker.support : Set X)
    · obtain ⟨U, hU, m, hMax, x', hx', hz, hFib⟩ :=
        actualOriginalSection_closedFibreChart f σ hσ hNodal a x hx h
      let : m.IsMaximal := hMax
      rcases hFib with hSmooth | hNode
      · obtain ⟨V, hV, hIso⟩ :=
          actualOriginalSmoothProj_unchangedAffineAtClosedFibre f σ hσ U hU m x' hSmooth hx' z hz
        exact hUnchanged z V hV hIso
      · obtain ⟨n⟩ := hNode
        obtain ⟨d⟩ := actualOriginalNodalProj_etaleContractionChartAtClosedFibre f σ hσ U hU m x' n hx' z hz
        let : Etale d.j := d.jEtale
        refine ⟨_, d.j, d.point, d.point_eq, inferInstance, d.A, d.original,
          expandedEtaleChart_toOriginal d.u d.w d.e, d.originalAffine, d.originalEtale,
          d.contraction_pullback.w, Or.inr ⟨?_⟩⟩
        exact {
          B := d.B
          u := d.u
          w := d.w
          e := d.e
          eEtale := d.eEtale
          v := d.v
          vEtale := d.vEtale
          ground_eq := by rw [← Category.assoc, d.node_ground, d.original_ground]
          j := d.j
          contraction_pullback := d.contraction_pullback }
    · let O : X.Opens := ⟨(σ.ker.support : Set X)ᶜ, σ.ker.support.isClosed.isOpen_compl⟩
      obtain ⟨V, hV, hx, hSub⟩ := exists_isAffineOpen_mem_and_subset (U := O) h
      let U : X.affineOpens := ⟨V, hV⟩
      have hDisj : Disjoint (σ.ker.support : Set X) (U.val : Set X) :=
        Set.disjoint_left.mpr fun _ hLeft hRight => hSub hRight hLeft
      exact hUnchanged z U hx (actualIdealDualRelativeProj_offSupportChart_isIso σ.ker U hDisj))
  obtain ⟨z, hz⟩ := (c σ).surjective x
  obtain ⟨Q, j, y, hy, _, A, a, k, hA, ha, w, hModel⟩ := hCharts z
  refine ⟨A, a, k y, ?_, hA, ha, hModel⟩
  rw [← Scheme.Hom.comp_apply, ← w, Scheme.Hom.comp_apply, hy, hz]

end WP.AlgebraicGeometry.MarkedCurves
