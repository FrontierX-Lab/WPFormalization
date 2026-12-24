import Papers.WP.Proof.Geometry.ActualFiniteCutLocalBoundary
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.AxisClass

/-! A genuine primitive trace lying in the entire finite simple/disjoint cut
is one of that SAME cut's actual primitive classes. No chosen label/period or
perimeter equality is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut
open Axial
open WP.External.HyperbolicPacking

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]

theorem primitive_mem_cut_of_axis_subset
    (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (u : PrimitiveAxis (DeckGroup Delta) univ) (hu : range u.axis⊆upstairsCut Delta F) :
    Classes.classOf Delta u∈F := by
  let g:=(deckEquiv Delta).symm u.deck
  have hdg : u.deck=deckEquiv Delta g := ((deckEquiv Delta).apply_symm_apply u.deck).symm
  have hhyp:=representedAxis_hyperbolic Delta u g hdg
  let P:=Axial.Classification.conjugator g hhyp
  have hrange : range u.axis=range (conjugateAxis P) :=
    representedAxis_range_eq Delta u g hhyp hdg
  have hP : range (conjugateAxis P)⊆upstairsCut Delta F := hrange ▸ hu
  obtain ⟨c,b,r,hc,hr,hgerm⟩:=cut_normalized_line_germ Delta F hs hd
    (conjugateAxis P 0) (hP (mem_range_self 0))
  have h0 : conjugateAxis P 0∈range (conjugateAxis (liftFrame Delta c b)) :=
    (hgerm.subset ⟨Metric.mem_ball_self hr,hP (mem_range_self 0)⟩).2
  have htB : conjugateAxis P (r/2)∈ball (conjugateAxis P 0) r := by
    rw [Metric.mem_ball,(Axial.isometry_conjugateAxis P).dist_eq,Real.dist_eq,
      sub_zero,abs_of_pos (half_pos hr)]
    linarith
  have ht : conjugateAxis P (r/2)∈range (conjugateAxis (liftFrame Delta c b)) :=
    (hgerm.subset ⟨htB,hP (mem_range_self (r/2))⟩).2
  have hline := geodesicLine_subset_of_two_points P (liftFrame Delta c b)
    (show (0:ℝ)≠r/2 by positivity) h0 ht
  have hclass : Classes.classOf Delta (Classes.representative Delta c)=Classes.classOf Delta u := by
    apply WP.V5.Stage1.CoreAmbientCut.class_eq_of_translated_axis Delta
      (Classes.representative Delta c) u b⁻¹
    intro x hx
    obtain ⟨t,ht⟩:=hline (hrange ▸ hx)
    have hx' : (b:SL(2,ℝ)) • conjugateAxis (classAxisFrame Delta c) t=x := by
      simpa only [liftFrame,Axial.conjugateAxis,mul_smul] using ht
    rw [←hx']
    change (b:SL(2,ℝ))⁻¹ • ((b:SL(2,ℝ)) • conjugateAxis (classAxisFrame Delta c) t)∈_
    rw [inv_smul_smul,classAxisFrame_range]
    exact mem_range_self t
  rw [Classes.class_representative] at hclass
  exact hclass ▸ hc

/-- Full projected trace containment, rather than intersection alone,
recovers membership in the actual complete finite cutting catalogue. -/
theorem primitive_mem_cut_of_trace_subset
    (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (c : Classes.Primitive Delta) (hc : Classes.trace Delta c⊆cutTrace Delta F) : c∈F := by
  have hmem:=primitive_mem_cut_of_axis_subset Delta F hs hd (Classes.representative Delta c)
    (fun x hx=>hc ⟨x,hx,rfl⟩)
  simpa only [Classes.class_representative] using hmem

end WP.V5.PreassignedCut
