import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodePair

/-! Descend the local analytic models onto the given affine open neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

theorem descend_pair [IsAffine W] [IsAffine Z] (r : W ⟶ F.prestable.curve)
    (q : Z ⟶ W) [Etale q] (m : Point Z) (A : LocalPair F (q ≫ r) m) :
    Nonempty (LocalPair F r (m ≫ q)) := by
  obtain ⟨B,hB,hb,hb'⟩ := affine_branch q m
  have hl := (here hb).2.1
  rw [hB] at hl
  have ht := tendsto_around.mpr hl
  have he (y : Point W) (hy : B y ≫ q = y) :
      B y ≫ (q ≫ r) ≫ p = y ≫ r ≫ p := by rw [Category.assoc q,← Category.assoc (B y),hy]
  have hp (w : Point Z) : w ≫ (q ≫ r) ≫ p = (w ≫ q) ≫ r ≫ p := by
    simp only [Category.assoc]
  refine ⟨{
    X := A.X ∘ B
    Y := A.Y ∘ B
    parameter := A.parameter
    left := by rw [Function.comp_apply,hB,A.left]
    right := by rw [Function.comp_apply,hB,A.right]
    regular := ?_
    unique := ?_
    image := ?_
  }⟩
  · filter_upwards [hb,ht.eventually A.regular] with y hy ha
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha
    rw [he y hy.1] at h₄ h₆
    refine ⟨h₁.comp (tendsto_around.mpr hy.2.1),h₂.comp (tendsto_around.mpr hy.2.1),
      fun f a h₀ hf => h₃ (B ∘ f) a (congrArg B h₀) (hy.2.2 f a h₀ hf),h₄,?_,?_⟩
    · intro h
      have hh := h₅ h
      unfold regularAt retained at hh
      have hh' : B y ≫ q ≫ r = y ≫ r := by rw [← Category.assoc,hy.1]
      rw [he y hy.1,hh',Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply (B y) q,hy.1] at hh
      exact hh
    intro hs h₀
    have hh := h₆ hs h₀
    unfold retained at hh
    rw [he y hy.1,← Category.assoc (B y) q,hy.1] at hh
    exact hh
  · obtain ⟨U,hU,hu⟩ := A.unique
    refine ⟨_,hb.and (ht.eventually hU),?_⟩
    intro a ha b hb₀ h hx hy
    have h' := hu (B a) ha.2 (B b) hb₀.2
      ((he a ha.1.1).trans (h.trans (he b hb₀.1.1).symm)) hx hy
    exact ha.1.1.symm.trans ((congrArg (fun w : Point Z => w ≫ q) h').trans hb₀.1.1)
  intro U hU
  have hm := (tendsto_around.mpr ((point_self m).comp q)).eventually hU
  obtain ⟨d,hd,h⟩ := A.image _ (hb'.and hm)
  rw [hp] at h
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with s hs a b ha hb₀ he' ht'
  obtain ⟨w,hw,hw',h₁,h₂⟩ := hs a b ha hb₀ he' ht'
  exact ⟨w ≫ q,hw.2,(hp w).symm.trans hw',
    (congrArg A.X hw.1).trans h₁,(congrArg A.Y hw.1).trans h₂⟩

theorem nodal_model [IsAffine S] [IsLocallyNoetherian S] [IsAffine W]
    (r : W ⟶ F.prestable.curve) [IsOpenImmersion r]
    (x : Point W) (hn : r (x o) ∉ (p).smoothLocus) : Nonempty (LocalPair F r x) := by
  obtain ⟨B,t,q,hq,rfl,hc⟩ := node_chart F r x hn
  obtain ⟨C⟩ := hc
  obtain ⟨A⟩ := node_pair F C t hn
  exact descend_pair F r q t A

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
