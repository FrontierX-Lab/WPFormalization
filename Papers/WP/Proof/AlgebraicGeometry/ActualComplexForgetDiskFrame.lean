import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskArrow
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkedLine
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedTransitionPoint

/-! One comparison arrow simultaneously realizes the germ and its cotangent factor. -/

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

open Tail SepTree.Cutting

open Metric Collision

variable {P : Pieces Y d} (R : P.Pairs) (p : Fin n) {i j : Index Y}

variable [∀ i, LocallyOfFiniteType (Y i).ground]

theorem realizes_branch_marked {x : Model d} {K : Set (Model d)} (hx : x ∈ (P i).coordinates.domain)
    (hK : K ⊆ (P j).coordinates.domain) (a : Pieces.Fibre R i j x K) :
    ∃ u : Arrow R, u.i = i ∧ u.j = j ∧ x ∈ u.branch.change.source ∧
      u.branch.change =ᶠ[𝓝 x] (Pieces.germ hx hK a).arrow ∧
      (fun z => (markedLine R p).changeFrame u ((complexify d).symm z)) =ᶠ[𝓝 x]
        fun z => factor R i j p (Pieces.branch hx hK a z).2 := by
  let _ := (R i j).affine
  let _ := (P i).affine
  let _ := (R i j).left
  let u : Arrow R := ⟨i,j,x,a.val.1,a.val.2,hx,hK a.property.1,
    a.property.2.1,a.property.2.2⟩
  let G := Pieces.germ hx hK a
  let B := u.branch
  have hm : x ∈ B.change.source := B.center
  have he := B.change.open_source.eventually_mem hm
  have hp : ∀ᶠ z in 𝓝 x, B.point z = G.point z := by
    apply unique_germ (R i j).span.left (B.regular x hm) G.lift.analytic
    · exact B.at_center.trans G.lift.at_center.symm
    filter_upwards [he,G.lift.projects] with z hz hz'
    exact (B.left z hz).trans hz'.symm
  refine ⟨u,rfl,rfl,hm,?_,?_⟩
  · filter_upwards [hp,he,G.side] with z hz hz' h
    apply (P j).coordinates.injOn (B.target (B.change.map_source hz')) h.2.1
    exact (B.right _ hz').symm.trans ((congrArg (· ≫ (R i j).span.right) hz).trans h.2.2)
  filter_upwards [hp,he] with z hz hz'
  have h : (complexify d).symm z ∈ (realDiagram R).overlap u := by
    change complexify d ((complexify d).symm z) ∈ B.change.source
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hz'
  rw [markedLine, MarkedComplexCharts.changeFrame_eq _ _ _ _ h]
  change factor R i j p (B.point (complexify d ((complexify d).symm z))) =
    factor R i j p (G.point z)
  rw [ContinuousLinearEquiv.apply_symm_apply,hz]

theorem arrow_germ_marked {f g : ℂ → Model d} {u v : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x)
    (hi : f x ∈ (P i).coordinates.domain) (hj : g x ∈ (P j).coordinates.domain)
    (h : ∀ᶠ z in 𝓝 x, ∃ e : P.curve i (f z) ⟶ P.curve j (g z),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (markedCotangentTransition e p ((P i).frames p) ((P j).frames p)).val * u z = v z) :
    ∃ a : Arrow R, a.i = i ∧ a.j = j ∧ f x ∈ a.branch.change.source ∧
      a.branch.change ∘ f =ᶠ[𝓝 x] g ∧
      (fun z => (markedLine R p).changeFrame a ((complexify d).symm (f z)) * u z) =ᶠ[𝓝 x] v := by
  obtain ⟨K,hc,h₀,hK⟩ := exists_compact_subset (P j).coordinates.isOpen hj
  have hm : ∀ᶠ z in 𝓝 (g x), z ∈ K := mem_interior_iff_mem_nhds.mp h₀
  let F := fun (a : Pieces.Fibre R i j (f x) K) (z : ℂ) =>
    factor R i j p (Pieces.branch hi hK a (f z)).2 * u z
  have hb : ∀ᶠ t in 𝓝 x, ∃ a : Pieces.Fibre R i j (f x) K,
      (Pieces.germ hi hK a).arrow (f t) = g t ∧ F a t = v t := by
    filter_upwards [h,hf.continuousAt.eventually ((P i).coordinates.isOpen.eventually_mem hi),
      hg.continuousAt.eventually hm,hf.continuousAt.eventually (branches_cover R hi hc hK)]
      with t ht ht' ht'' ht'''
    obtain ⟨e,he⟩ := ht
    obtain ⟨w,hw,_⟩ := realizes_iso R ht' (hK ht'') e
    obtain ⟨a,ha⟩ := ht''' (g t,w) ⟨ht'',hw.1,hw.2.1⟩
    refine ⟨a,(congrArg Prod.fst ha).symm,?_⟩
    have hw' : (Pieces.branch hi hK a (f t)).2 = w := (congrArg Prod.snd ha).symm
    unfold F
    rw [hw', factor_point ht' (hK ht'') e hw p, scalarOf, complexPointEval,
      Scheme.Hom.id_appTop,Category.id_comp]
    exact he
  let _ := fibre_finite R hi hc hK
  obtain ⟨a,ha⟩ := frequently_exists.mp ((hb.filter_mono nhdsWithin_le_nhds).frequently :
    ∃ᶠ t in 𝓝[≠] x, ∃ a : Pieces.Fibre R i j (f x) K,
      (Pieces.germ hi hK a).arrow (f t) = g t ∧ F a t = v t)
  have h₁ : (Pieces.germ hi hK a).arrow ∘ f =ᶠ[𝓝 x] g :=
    (((Pieces.germ hi hK a).analytic.comp hf).frequently_eq_iff_eventually_eq hg).mp
      (ha.mono fun _ h => h.1)
  have h₂ : AnalyticAt ℂ (F a) x := ((factor_branch R hi hK a p).comp hf).mul hu
  have h₃ : F a =ᶠ[𝓝 x] v :=
    (h₂.frequently_eq_iff_eventually_eq hv).mp (ha.mono fun _ h => h.2)
  obtain ⟨w,hw,hw',hw'',he,hf'⟩ := realizes_branch_marked R p hi hK a
  refine ⟨w,hw,hw',hw'',(he.comp_tendsto hf.continuousAt.tendsto).trans h₁,?_⟩
  exact ((hf'.comp_tendsto hf.continuousAt.tendsto).mul
    (EventuallyEq.rfl : u =ᶠ[𝓝 x] u)).trans h₃

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
