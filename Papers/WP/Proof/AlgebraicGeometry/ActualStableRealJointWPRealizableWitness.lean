import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSingular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableBranch
/-! Two specializations in a family with a singular central curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Topology
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Sheet Smoothing Forget.Fibre.Jet PencilSlice

local notation "o" => IsLocalRing.closedPoint ℂ
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {I : Type}


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

variable {S Z : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection
local notation "X" => F.prestable.curve

theorem witnesses [IsAffine S] [IsLocallyNoetherian S] {v : Point S}
    (l : Ultrafilter I) {u : I → Point S} (hu : PointLimit u (l : Filter I) v)
    (hn : ¬ Smooth (pullback.snd (p) v)) :
    ∃ (a b : I → Point (X)) (x y : Point (X)),
      Brody.Converges a (l : Filter I) x ∧ Brody.Converges b (l : Filter I) y ∧
      x o ∉ (p).smoothLocus ∧ y o ∈ (p).smoothLocus ∧
      (∀ t, y ≠ v ≫ F.prestable.marks t) ∧
      ∀ᶠ i in (l : Filter I), a i ≫ p = u i ∧ b i ≫ p = u i ∧
        (∀ t, a i ≠ u i ≫ F.prestable.marks t) ∧ ∀ t, b i ≠ u i ≫ F.prestable.marks t := by
  obtain ⟨x,hx,hn'⟩ := singular F v hn
  obtain ⟨B,m,j,hj,hm,⟨C⟩⟩ := node_chart F (𝟙 (X)) x hn'
  rw [Category.comp_id] at C
  have hs : j (m o) ∉ (p).smoothLocus := by rwa [← Scheme.Hom.comp_apply,hm]
  have hm' : m ≫ j ≫ p = v := by rw [← Category.assoc,hm,hx]
  have hv : PointLimit u (l : Filter I) (m ≫ j ≫ p) := by rwa [hm']
  obtain ⟨w,b,c,hw,hb,hc,h⟩ := specialize F C m hs hv
  have he : w ≫ j ≫ p = v := by
    have h₁ := hc.comp (j ≫ p)
    have h₂ : PointLimit u (l : Filter I) (w ≫ j ≫ p) := h₁.congr (h.mono fun _ hi => hi.2)
    exact h₂.unique hu
  have hy : ∀ i, w ≫ j ≠ (w ≫ j ≫ p) ≫ F.prestable.marks i :=
    fun i h => hw.2 ⟨i,h⟩
  refine ⟨fun i => b i ≫ j,fun i => c i ≫ j,m ≫ j,w ≫ j,
    ⟨_,inferInstance,j,b,m,hb,rfl,.of_forall fun _ => rfl⟩,
    ⟨_,inferInstance,j,c,w,hc,rfl,.of_forall fun _ => rfl⟩,hs,hw.1,by rwa [← he],?_⟩
  have hb' := (tendsto_around.mpr hb).eventually (away_marks F j m hs)
  have hc' : ∀ᶠ i in (l : Filter I), ∀ t, c i ≫ j ≠ u i ≫ F.prestable.marks t := by
    rw [eventually_all]
    intro t
    by_contra hf
    have eq : ∀ᶠ i in (l : Filter I), c i ≫ j = u i ≫ F.prestable.marks t :=
      Ultrafilter.frequently_iff_eventually.mp (by
        intro heq
        exact hf (heq.mono fun _ hi e => hi e))
    apply hy t
    rw [he]
    have hc₁ : Brody.Converges (fun i => c i ≫ j) l (w ≫ j) :=
      ⟨_,inferInstance,j,c,w,hc,rfl,.of_forall fun _ => rfl⟩
    have hc₂ : Brody.Converges (fun i => c i ≫ j) l (v ≫ F.prestable.marks t) :=
      ⟨_,inferInstance,F.prestable.marks t,u,v,hu,rfl,eq.mono fun _ e => e.symm⟩
    exact Brody.Converges.unique (p) hc₁ hc₂
  filter_upwards [h,hb',hc'] with i hi hi' hi''
  refine ⟨by rw [Category.assoc,hi.1],by rw [Category.assoc,hi.2],?_,hi''⟩
  rw [← hi.1]
  exact fun t e => hi' ⟨t,e⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
