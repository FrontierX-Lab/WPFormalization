import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickJet

/-! An analytic arc in a closed fibre is analytic in every genuine disk around its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}


namespace Fibre

open Tail SepTree.Cutting Metric

variable {P : Pieces Y d} {j : Index Y} {x : Model d}
    (hx : x ∈ (P j).coordinates.domain)

namespace MarkDisk

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)
local notation "base" => StableMarkedFamilyOver.family (P.family j)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections


open StableReal.Joint StableReal.Joint.Surface
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus
open Deligne.Retained Deligne.Retained.Valuation

local notation "ε" => actualMarkedOpenEvaluation
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))


variable {S T W : Scheme.{0}} [IsAffine W] (u : W ⟶ S) (j₀ : T ⟶ S)
    [IsClosedImmersion j₀] {q : T ⟶ k} (D : Disk q)
    {a : ℂ → Point W} {z : ℂ}

theorem arc (ha : AnalyticPoints a z)
    (h : ∀ᶠ v in 𝓝 z, ∃ b : Point T, a v ≫ u = b ≫ j₀ ∧ b ≫ q = 𝟙 _)
    (hy : a z ≫ u = D.point 0 ≫ j₀) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ f z = 0 ∧
      ∀ᶠ t in 𝓝 z, f t ∈ ball (0 : ℂ) D.r ∧ a t ≫ u = D.point (f t) ≫ j₀ := by
  let p := Position.axis.symm z
  have hp : Position.axis p = z := Position.axis.apply_symm_apply _
  have hl := Position.axis.continuous.continuousAt (x := p) |>.tendsto
  rw [hp] at hl
  have hc : AnalyticPoints (a ∘ Position.axis) p := by
    filter_upwards [hl.eventually ha] with v hv r
    exact (hv r).comp (Position.axis.analyticAt _)
  have hm : (a ∘ Position.axis) p ≫ u = D.localPoint 0 ≫ D.j ≫ j₀ := by
    rw [Function.comp_apply,hp,hy,← Category.assoc]
    rfl
  obtain ⟨V,hV,l,r,b,h₁,hb,h₂⟩ := Position.immersed_lift u j₀ D.j hc
    ((hl.eventually h).mono fun _ ⟨w,hw,_⟩ => ⟨w,hw⟩) (D.localPoint 0) hm
  let c := fun t => b t ≫ r
  have hc' : AnalyticPoints c p := hb.comp r
  have he : ∀ᶠ t in 𝓝 p, (a ∘ Position.axis) t ≫ u = c t ≫ D.j ≫ j₀ := by
    filter_upwards [h₂] with t ht
    rw [← ht,Category.assoc,h₁,← Category.assoc]
  have hg : ∀ᶠ t in 𝓝 p, c t ≫ D.j ≫ q = 𝟙 _ := by
    filter_upwards [he,hl.eventually h] with t ht h'
    obtain ⟨w,hw,hw'⟩ := h'
    have hv : c t ≫ D.j = w := (cancel_mono j₀).mp ((Category.assoc _ _ _).trans
      (ht.symm.trans hw))
    rw [← Category.assoc,hv,hw']
  have h₀ : c p = D.localPoint 0 := (cancel_mono (D.j ≫ j₀)).mp (he.self_of_nhds.symm.trans hm)
  have hi := D.inside _ (mem_closedBall_self D.pos.le)
  have hr := D.A.recovers hc' hg hi h₀
  let f := fun t => Position.axis (D.A.read (c (Position.axis.symm t))) - D.c
  have hread : AnalyticAt ℂ (fun t => D.A.read (c t)) (Position.axis.symm z) :=
    D.A.read_analytic hc'
  have hf : AnalyticAt ℂ f z :=
    ((Position.axis.analyticAt _).comp (hread.comp (Position.axis.symm.analyticAt z))).sub
      (analyticAt_const (v := D.c))
  have hf₀ : f z = 0 := by
    change Position.axis (D.A.read (c p)) - D.c = _
    rw [h₀,Disk.localPoint,D.A.read_point hi]
    exact add_sub_cancel_left _ _
  have ht : Tendsto f (𝓝 z) (𝓝 0) := hf₀ ▸ hf.continuousAt
  refine ⟨f,hf,hf₀,?_⟩
  filter_upwards [ht.eventually (ball_mem_nhds _ D.pos),
    Position.axis.symm.continuous.continuousAt.eventually (he.and hr)] with t ht ht'
  have hu : D.coord (f t) = D.A.read (c (Position.axis.symm t)) := by
    funext i
    rw [Subsingleton.elim i 0]
    exact add_sub_cancel _ _
  have hv := ht'.1
  rw [Function.comp_apply,Position.axis.apply_symm_apply,ht'.2.2,← hu,← Category.assoc] at hv
  exact ⟨ht,hv⟩

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
