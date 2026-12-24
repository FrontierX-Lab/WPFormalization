import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeDetects

/-! A smoothing coordinate vanishes along every family of nodes specializing to the given one. -/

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

def Detects (a : Point (bad F)) (f : Model d → ℂ) : Prop :=
  ∀ (l : Ultrafilter (Model d)) (w : Model d → Point (bad F)),
    (l : Filter (Model d)) ≤ 𝓝 x → PointLimit w l a →
    (∀ᶠ y in (l : Filter (Model d)), w y ≫ projection F = s y) →
    ∀ᶠ y in (l : Filter (Model d)), f y = 0

theorem exact_parameter (a : Nodes F (s x)) (v₀ : Model d)
    (hn : ¬ liftable F hs (a.val ≫ inc F) v₀) :
    ∃ f : Model d → ℂ, AnalyticAt ℂ f x ∧ f x = 0 ∧
      (∀ v, fderiv ℂ f x v = 0 ↔ liftable F hs (a.val ≫ inc F) v) ∧
      (∀ᶠ y in 𝓝 x, Smooth (pullback.snd p (s y)) → f y ≠ 0) ∧
      Detects F (s := s) (x := x) a.val f := by
  let y := a.val ≫ inc F
  have he : y ≫ p = s x := (Category.assoc _ _ _).trans a.property
  obtain ⟨Z,j,z,hz,hj,h⟩ :=
    actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase (p)
      (fun K _ b => (F.prestable.geometricFibres K b).nodal) (y o)
  obtain ⟨m,hm,_⟩ := actualEtale_lift_algebraicallyClosedPoint j y z hz
  rcases h with ⟨_,hd⟩ | hC
  · let _ : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth 1 _
    obtain ⟨w,hw,hw'⟩ := Jet.lift (j ≫ p) (Jet.point hs v₀) m
      (by rw [Jet.point_red,← Category.assoc,hm,he])
    exact (hn ⟨w ≫ j,by rw [← Category.assoc,hw,hm],by rw [Category.assoc,hw']⟩).elim
  obtain ⟨C⟩ := hC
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
  obtain ⟨ha,r,hr₀,hq⟩ := lift_zero F C m _ (hr v₀) h₀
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
  have hr' : V r x ≠ 0 := by rw [eV,hu.at_center]; exact hr₀
  have hn₀ : fderiv ℂ f x v₀ ≠ 0 := fun e => hn ((ht' v₀).mp e)
  have hc : ContinuousAt (fun y => fderiv ℂ f y v₀) x :=
    ((hv _).fderiv.continuousAt.clm_apply continuousAt_const)
  refine ⟨f,hv _,by unfold f; rw [eV,hu.at_center,ha],
    by change ∀ v, _ ↔ liftable F hs y v; rw [← hm]; exact ht',?_,?_⟩
  · filter_upwards [hc.eventually_ne hn₀,(hv r).continuousAt.eventually_ne hr',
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
    exact h.mono fun y hy => (eV _ y).trans hy


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
