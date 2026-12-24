import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSplit

/-! A uniformly parametrized disk near any mark of any stable family. -/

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


variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

include hx in
theorem mark_chart (i : Fin n) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ (base).prestable.curve)
      (_ : IsOpenImmersion u)
      (A : LocalChart (u ≫ pr ≫ (P.family j).ground) (d + 1))
      (w : Model (d + 1)), w ∈ A.domain ∧
      A.point w ≫ u = (coords).point x ≫ (mark) i := by
  let M := (base).prestable.smoothMarks i
  let _ := M.open_j
  let _ := M.smooth
  let _ := RationalGluing.smooth_open_dimension (base) M.j
  let _ := Patch.ground_dimension (P := P) (j := j)
  let p := (M.j ≫ pr) ≫ (P.family j).ground
  let v := (coords).point x ≫ M.sectionLift
  have hd : SmoothOfRelativeDimension (d + 1) p := by
    rw [Nat.add_comm]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + d) ((M.j ≫ pr) ≫ (P.family j).ground))
  obtain ⟨U,hU,u,hu,f,hf,b,hb,hf'⟩ := smooth_coordinate (d := d + 1) p v
  have he : b ≫ u ≫ p = 𝟙 _ := by
    rw [← Category.assoc,hb,show p = (M.j ≫ pr) ≫ _ from rfl,show v = _ ≫ M.sectionLift from rfl,
      Category.assoc ((coords).point x),← Category.assoc M.sectionLift,
      ← Category.assoc M.sectionLift,M.factor,
      (base).prestable.section_eq,Category.id_comp]
    exact (coords).ground_eq hx
  have hf₀ : f ≫ scalar (d + 1) = (u ≫ M.j) ≫ pr ≫ (P.family j).ground := by
    rw [hf',Category.assoc]
    exact congrArg (u ≫ ·) (Category.assoc _ _ _)
  obtain ⟨A,_,h₁,h₂⟩ := LocalChart.exists_at hf₀ (by
    rw [← hf₀,hf']
    exact he : b ≫ (u ≫ M.j) ≫ pr ≫ (P.family j).ground = 𝟙 _)
  refine ⟨_,hU,u ≫ M.j,inferInstance,A,A.read b,h₁,?_⟩
  rw [h₂,← Category.assoc,hb,show v = _ ≫ M.sectionLift from rfl,Category.assoc,M.factor]

include hx in
theorem coordinates (i : Fin n) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ (base).prestable.curve)
      (_ : IsOpenImmersion u) (a : Model d × ℂ → Point U) (t : Γ(U, ⊤)),
      (∀ᶠ y in 𝓝 x, a (y, 0) ≫ u = (coords).point y ≫ (mark) i) ∧
      ∀ᶠ q in 𝓝 (x, (0 : ℂ)), AnalyticPoints a q ∧
        a q ≫ u ≫ pr = (coords).point q.1 ∧
        complexPointEval (a q) t = q.2 + complexPointEval (a (q.1, 0)) t := by
  let _ := (P j).affine
  obtain ⟨U,hU,u,hu,A,w,hw,ha⟩ := mark_chart hx i
  obtain ⟨s,hs,hsw,hst⟩ := System.mark_in_chart hx u A hw i ha.symm
  let v := fun y => A.point y ≫ u ≫ pr
  let f := fun y => (coords).read (v y)
  have he : v w = (coords).point x := by
    change A.point w ≫ u ≫ pr = _
    rw [← Category.assoc,ha,Category.assoc,(base).prestable.section_eq]
    exact Category.comp_id _
  have hv : AnalyticPoints v w := (A.analytic w hw).comp (u ≫ pr)
  have hf : AnalyticAt ℂ f (s x) := by rw [hsw]; exact (coords).read_analytic hv
  have hl : f ∘ s =ᶠ[𝓝 x] id := by
    filter_upwards [hst,(coords).isOpen.eventually_mem hx] with y hy hy'
    change (coords).read (A.point (s y) ≫ u ≫ pr) = y
    rw [← Category.assoc,hy,Category.assoc,(base).prestable.section_eq]
    exact (congrArg (coords).read (Category.comp_id ((coords).point y))).trans
      ((coords).read_point hy')
  obtain ⟨l,b,hb,hb'⟩ := split hf hs hl
  let t := A.projection.appTop ((Scheme.ΓSpecIso (Poly (d + 1))).inv.hom (MvPolynomial.X l))
  have ht (z) (hz : z ∈ A.domain) : complexPointEval (A.point z) t = z l := by
    have ev : complexPointEval (A.point z) t =
        complexPointEval (A.point z ≫ A.projection)
          ((Scheme.ΓSpecIso (Poly (d + 1))).inv.hom (MvPolynomial.X l)) := by
      rw [complexPointEval,complexPointEval,Scheme.Hom.comp_appTop]
      rfl
    rw [ev,A.section_eq z hz]
    simp [param, complexPointEval, Scheme.ΓSpecIso_naturality]
  refine ⟨U,hU,u,hu,A.point ∘ b,t,?_,?_⟩
  · filter_upwards [hb,hst] with y hy hy'
    rw [Function.comp_apply,hy,hy']
  have hg : ∀ᶠ z in 𝓝 w, v z ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [A.isOpen.eventually_mem hw] with z hz
    rw [show v z = A.point z ≫ u ≫ pr from rfl,Category.assoc,Category.assoc]
    exact A.ground_eq hz
  have hc := (coords).recovers hv hg hx he
  have ht' := hb'.self_of_nhds.1.continuousAt.tendsto
  rw [hb.self_of_nhds,hsw] at ht'
  have hs' := hs.continuousAt.tendsto
  rw [hsw] at hs'
  filter_upwards [hb',ht'.eventually hc,ht'.eventually (A.isOpen.eventually_mem hw),
    (continuous_fst.tendsto (x,(0 : ℂ))).eventually
      (hb.and (hs'.eventually (A.isOpen.eventually_mem hw)))] with q hq hq' hm hm'
  refine ⟨?_,hq'.2.trans (congrArg (coords).point hq.2.1),?_⟩
  · filter_upwards [hq.1.eventually_analyticAt,
      hq.1.continuousAt.eventually (A.isOpen.eventually_mem hm)] with t ht ht' r
    exact ((show RegularNear _ _ from A.analytic _ ht').self_of_nhds r).comp ht
  · rw [Function.comp_apply,Function.comp_apply,hm'.1,ht _ hm,ht _ hm'.2]
    exact hq.2.2

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
