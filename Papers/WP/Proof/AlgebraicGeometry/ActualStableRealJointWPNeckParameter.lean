import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDescend

/-! Identify the obstruction parameter with the product of the two actual sheet coordinates. -/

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
local notation "o" => IsLocalRing.closedPoint ℂ
variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat finite_bad

open Forget.Fibre
variable {d : ℕ} [IsLocallyNoetherian S] [IsAffine S]
  {s : Model d → Point S} {x : Model d} (hs : AnalyticPoints s x)

theorem modeled_parameter (a : Nodes F (s x)) (v₀ : Model d)
    (hn : ¬ liftable F hs (a.val ≫ inc F) v₀) :
    ∃ f : Model d → ℂ, AnalyticAt ℂ f x ∧ f x = 0 ∧
      (∀ v, fderiv ℂ f x v = 0 ↔ liftable F hs (a.val ≫ inc F) v) ∧
      (∀ᶠ y in 𝓝 x, Smooth (pullback.snd p (s y)) → f y ≠ 0) ∧
      Detects F (s := s) (x := x) a.val f ∧
      ∃ M : Sheet.ModelAt F (a.val ≫ inc F), M.pair.parameter ∘ s =ᶠ[𝓝 x] f := by
  let y := a.val ≫ inc F
  have he : y ≫ p = s x := (Category.assoc _ _ _).trans a.property
  have hy : y o ∉ (p).smoothLocus := by
    have h : y o ∈ Set.range (inc F) := ⟨_,rfl⟩
    rw [inc_range] at h
    exact h
  obtain ⟨B,r,hb,b,hb'⟩ := Scheme.exists_Spec_apply_eq (y o)
  obtain ⟨m₀,hm₀,hm₁⟩ := actualEtale_lift_algebraicallyClosedPoint r y b hb'
  obtain ⟨Z,m,q,hq,hqm,hC⟩ := Sheet.node_chart F r m₀ (by rwa [hm₁,hb'])
  obtain ⟨C⟩ := hC
  let j := q ≫ r
  have hm : m ≫ j = y := (Category.assoc m q r).symm.trans
    ((congrArg (fun w => w ≫ r) hqm).trans hm₀)
  change ActualRelativeStandardNodeChart (p) j at C
  let _ := C.coeffRing
  let _ := C.vEtale
  change ¬ liftable F hs y v₀ at hn
  rw [← hm] at he hn
  have ht : special C m ≫ C.v = s x := by
    rw [Category.assoc,C.projection_eq] at he
    simpa only [special,Category.assoc] using he
  obtain ⟨u,hu⟩ := affine_lift C.v hs ht
  let t := Jet.point hu.analytic
  have hr (v : Model d) : red ≫ t v = special C m :=
    (Jet.point_red hu.analytic v).trans hu.at_center
  have hp (v : Model d) : t v ≫ C.v = Jet.point hs v :=
    point_comp hs hu.analytic C.v hu.projects v
  have h₀ : ¬ ∃ w : D ⟶ F.prestable.curve, red ≫ w = m ≫ j ∧ w ≫ p = t v₀ ≫ C.v := by
    rw [hp]; exact hn
  obtain ⟨ha,r₁,hr₀,hq⟩ := lift_zero F C m _ (hr v₀) h₀
  let V (a : C.coeff) (y : Model d) :=
    complexPointEval (u y) ((Scheme.ΓSpecIso (CommRingCat.of C.coeff)).inv a)
  have eV (a : C.coeff) (y : Model d) : V a y = pull (u y) a := (element _ _).symm
  let f := V C.smoothing
  have hv (a : C.coeff) : AnalyticAt ℂ (V a) x := by
    exact hu.analytic.self_of_nhds _
  have hd (y : Model d) (h : AnalyticPoints u y) (v : Model d) :
      (pull (Jet.point h v) C.smoothing).snd = fderiv ℂ f y v := by
    rw [jet_element,Jet.point_value]
    rfl
  have ht' (v : Model d) : fderiv ℂ f x v = 0 ↔
      ∃ w : D ⟶ F.prestable.curve, red ≫ w = m ≫ j ∧ w ≫ p = Jet.point hs v := by
    rw [← hp,criterion C m _ (hr v₀) h₀ _ (hr v)]
    exact Iff.symm (congrArg (· = 0) (hd x hu.analytic v) |>.to_iff)
  have hr' : V r₁ x ≠ 0 := by rw [eV,hu.at_center]; exact hr₀
  have hn₀ : fderiv ℂ f x v₀ ≠ 0 := fun e => hn ((ht' v₀).mp e)
  have hc : ContinuousAt (fun y => fderiv ℂ f y v₀) x :=
    ((hv _).fderiv.continuousAt.clm_apply continuousAt_const)
  refine ⟨f,hv _,by unfold f; rw [eV,hu.at_center,ha],
    by change ∀ v, _ ↔ liftable F hs y v; rw [← hm]; exact ht',?_,?_,?_⟩
  · filter_upwards [hc.eventually_ne hn₀,(hv r₁).continuousAt.eventually_ne hr',
      hu.projects,eventually_eventually_nhds.mpr hu.analytic] with y hdy hry hpy huy
    intro hy hf
    have hhy : AnalyticPoints u y := huy
    apply hdy
    rw [← hd y hhy v₀]
    unfold f at hf
    rw [eV] at hry hf
    exact hq (u y) hry hf _ (Jet.point_red hhy v₀) (by rwa [hpy])
  · intro l w hl hw hw'
    have hu' : PointLimit u l (special C m) := by
      rw [← hu.at_center]
      exact fun r => ((hu.analytic.self_of_nhds r).continuousAt.tendsto).mono_left hl
    have h := detects F C hw hu' hm (hw'.and (hu.projects.filter_mono hl) |>.mono
      fun _ h => h.1.trans h.2.symm)
    exact h.mono fun t h₁ => (eV _ t).trans h₁
  obtain ⟨A,hA⟩ := Sheet.node_pair_branch F C m (by
    rw [← Scheme.Hom.comp_apply,hm]
    exact hy)
  obtain ⟨D',hd'⟩ := Sheet.descend_pair_branch F r q m A
  let M : Sheet.ModelAt F y := ⟨_,r,m ≫ q,by rw [Category.assoc]; exact hm,D'⟩
  refine ⟨M,?_⟩
  have hto : Tendsto u (𝓝 x) (Sheet.around (special C m)) := by
    rw [← hu.at_center]
    exact Sheet.tendsto_around.mpr fun r => (hu.analytic.self_of_nhds r).continuousAt
  filter_upwards [hto.eventually hA,hu.projects] with z hz hz'
  change D'.parameter (s z) = V C.smoothing z
  rw [hd',← hz',hz,eV]


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
