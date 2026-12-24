import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjRegularOpen
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.Topology.KrullDimension

/-! Surjectivity of the original projective contraction via the actual dense complement of its marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [GeometricallyConnected f]
  (σ : Y ⟶ X) [IsClosedImmersion σ] (hσ : σ ≫ f = 𝟙 Y)

include hσ in
/-- The complement of the actual closed section is dense because its original
connected curve fibres have positive dimension. -/
theorem actualCurveSection_offSupport_dense
    (hDim : ∀ y : Y, topologicalKrullDim ↥(f.fiber y) = 1) :
    Dense ((σ.ker.support : Set X)ᶜ) := by
  rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq, dense_iff_inter_open]
  intro U hU hNonempty
  obtain ⟨x, hx⟩ := hNonempty
  by_contra hMissing
  have hSub : U ⊆ Set.range σ := by
    intro x' hx'
    by_contra hOut
    exact hMissing ⟨x', hx', hOut⟩
  let y := f x
  let s := f.asFiber x
  let g := f.fiberι y
  have hs : g s = x := f.fiberι_asFiber x
  have hg (t : f.fiber y) : f (g t) = y := by
    have h : g t ∈ f ⁻¹' {y} := f.range_fiberι y ▸ Set.mem_range_self t
    exact h
  have hfσ (t : Y) : f (σ t) = t := by
    rw [← Scheme.Hom.comp_apply, hσ]
    rfl
  have hι (t : f.fiber y) (ht : g t ∈ Set.range σ) : g t = σ y := by
    obtain ⟨v, hv⟩ := ht
    have hv' : v = y := by rw [← hfσ v, hv, hg]
    exact hv.symm.trans (congrArg σ hv')
  have hPre : g ⁻¹' Set.range σ = ({s} : Set (f.fiber y)) := by
    ext t
    constructor
    · intro ht
      have h' : g t = g s := (hι t ht).trans (hι s (hs.symm ▸ hSub hx)).symm
      exact g.isEmbedding.injective h'
    · intro ht
      change t = s at ht
      rw [ht]
      change g s ∈ Set.range σ
      rw [hs]
      exact hSub hx
  have hUn : g ⁻¹' U = ({s} : Set (f.fiber y)) := by
    apply Set.Subset.antisymm
    · rw [← hPre]
      exact Set.preimage_mono hSub
    · intro t ht
      change t = s at ht
      change g t ∈ U
      rwa [ht, hs]
  have hOp : IsOpen ({s} : Set (f.fiber y)) := hUn ▸ hU.preimage g.continuous
  have hCl : IsClosed ({s} : Set (f.fiber y)) := hPre ▸ σ.isClosedEmbedding.isClosed_range.preimage g.continuous
  have hAll := (show IsClopen ({s} : Set (f.fiber y)) from ⟨hCl, hOp⟩).eq_univ (Set.singleton_nonempty s)
  let : Subsingleton (f.fiber y) := ⟨fun a b => by
    have ha : a ∈ ({s} : Set (f.fiber y)) := hAll.symm ▸ Set.mem_univ a
    have hb : b ∈ ({s} : Set (f.fiber y)) := hAll.symm ▸ Set.mem_univ b
    exact ha.trans hb.symm⟩
  have hZero := topologicalKrullDim_zero_of_discreteTopology ↥(f.fiber y)
  rw [hDim] at hZero
  exact (by decide : ¬((1 : WithBot ℕ∞) ≤ 0)) hZero

variable [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]

include hσ in
/-- The actual proper contraction is surjective. It is already invertible
away from the dense complement of the original section. -/
theorem actualCurveSectionProj_surjective
    (hDim : ∀ y : Y, topologicalKrullDim ↥(f.fiber y) = 1) :
    Surjective (actualIdealDualRelativeProj_toBase σ.ker) := by
  let c := actualIdealDualRelativeProj_toBase σ.ker
  let : IsProper c := actualMarkedIdealDualRelativeProj_toBase_isProper σ
  have hDense := actualCurveSection_offSupport_dense f σ hσ hDim
  have hSub : ((σ.ker.support : Set X)ᶜ) ⊆ Set.range c := by
    intro x hx
    let O : X.Opens := ⟨(σ.ker.support : Set X)ᶜ, σ.ker.support.isClosed.isOpen_compl⟩
    obtain ⟨V, hV, hx', hVsub⟩ := exists_isAffineOpen_mem_and_subset (U := O) hx
    let U : X.affineOpens := ⟨V, hV⟩
    let a := hV.fromSpec
    let p := pullback.snd c a
    let t := hV.isoSpec.hom ⟨x, hx'⟩
    have ht : a t = x := by
      change a (hV.isoSpec.hom ⟨x, hx'⟩) = _
      rw [← Scheme.Hom.comp_apply, hV.isoSpec_hom_fromSpec]
      rfl
    have hDisj : Disjoint (σ.ker.support : Set X) (U.val : Set X) :=
      Set.disjoint_left.mpr fun _ hLeft hRight => hVsub hRight hLeft
    let : IsIso p := actualIdealDualRelativeProj_offSupportChart_isIso σ.ker U hDisj
    let j := inv p ≫ pullback.fst c a
    have hj : j ≫ c = a := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact IsIso.inv_hom_id_assoc p a
    exact ⟨j t, (congrArg (fun g : Spec Γ(X, V) ⟶ X => g t) hj).trans ht⟩
  have hr : IsClosed (Set.range c) := c.isClosedMap.isClosed_range
  have hFull : closure ((σ.ker.support : Set X)ᶜ) ⊆ Set.range c := closure_minimal hSub hr
  exact ⟨fun x => hFull (hDense x)⟩

end WP.AlgebraicGeometry.MarkedCurves
