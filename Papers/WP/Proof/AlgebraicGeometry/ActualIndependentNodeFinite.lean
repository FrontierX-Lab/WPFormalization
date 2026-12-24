import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeControl
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothFromFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealBadProjection

/-! The relative singular subscheme is finite, with convergence on an affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open SmoothingDensity Filter
open scoped _root_.Topology
variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat

theorem finite_bad : IsFinite (projection F) := by
  suffices LocallyQuasiFinite (projection F) from .of_isProper_of_locallyQuasiFinite _
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  let q := (p).fiberToSpecResidueField y
  let _ : IsProper q := MorphismProperty.pullback_snd (p) _ inferInstance
  let _ : LocallyOfFinitePresentation q := MorphismProperty.pullback_snd (p) _ inferInstance
  let _ : IsLocallyNoetherian ((p).fiber y) := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥((p).fiber y) := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsNoetherian ((p).fiber y) := ⟨⟩
  have hn := actualNodalCurve_nonSmooth_finite q
    (F.prestable.geometricFibres (S.residueField y) (S.fromSpecResidueField y)).nodal
  apply Set.Finite.subset ((hn.image ((p).fiberι y)).preimage
    (inc F).isClosedEmbedding.injective.injOn)
  intro z hz
  have he : (p) (inc F z) = y := hz
  subst y
  refine ⟨(p).asFiber (inc F z),?_,(p).fiberι_asFiber _⟩
  intro hv
  have hw : inc F z ∈ Set.range (inc F) := Set.mem_range_self _
  rw [inc_range] at hw
  exact hw (mem_smoothLocus_of_mem_residue_fibre_smoothLocus (p) _ hv)

theorem finite_limit {T : Scheme.{0}} [IsAffine S] [IsAffine T] (r : T ⟶ S) [IsFinite r]
    {I : Type} {l : Ultrafilter I} {w : I → Point T} {x : Point S}
    (h : PointLimit (fun i => w i ≫ r) l x) :
    ∃ z : Point T, PointLimit w l z ∧ z ≫ r = x := by
  obtain ⟨b,hb⟩ := integral_limit (w := fun i => complexPointEval (w i))
    r.finite_appTop.to_isIntegral (fun t => ⟨complexPointEval x t,by
      simpa only [← RingHom.comp_apply,eval_comp] using h t⟩)
  have hz : PointLimit w l (ofEval b) := by
    intro t
    rw [eval_ofEval]
    exact hb t
  exact ⟨_,hz,(hz.comp _).unique h⟩


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
