import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularKept
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNodeLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRankSmooth

/-! Full rank where the moving point is regular, even on a singular curve. -/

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

namespace Projection

open Fibre Tail

local notation "o" => IsLocalRing.closedPoint ℂ

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (R : P.Pairs) (B : Q.Pairs)
    {C : StableMarkedCurveFamily k g n}

theorem rank_kept (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (h : Keeps (Q.family i).family.prestable ((Q i).coordinates.point z o)) :
    Function.Surjective (fderiv ℂ (F.onChart i) z) := by
  let M := Q.family i
  have := M.noetherian
  let U : M.base.Opens :=
    ⟨{x | Keeps M.family.prestable x}, keeps_open M.ground M.family hr⟩
  have := reduced_piece Q i
  let D := (stableSystem hr).obj (Q.family i)
  let L := F i
  let C := L.chart.span
  have hs := Submersion.smooth_restrict D C U.ι
    (Submersion.chart Q hZ i) (Submersion.chart P hY (F.onIndex i)) L.chart.etale
    (fun y => y.property)
  have hi : Set.range ((Q i).coordinates.point z) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t o]
    exact h
  let y := IsOpenImmersion.lift U.ι ((Q i).coordinates.point z) hi
  have he : L.point z ≫ C.left = y ≫ U.ι :=
    (L.left z hz).trans (IsOpenImmersion.lift_fac _ _ hi).symm
  obtain ⟨f, hf, hf₀, hf'⟩ := L.section_of_smooth hz (pullback.fst C.left U.ι)
    (pullback.lift (L.point z) y he) (pullback.lift_fst _ _ _) hs
  have hE : F.onChart i ∘ f =ᶠ[𝓝 (F.onChart i z)] id := hf'
  have hd := hE.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (show DifferentiableAt ℂ (F.onChart i) (f (F.onChart i z)) by
    rw [show f (F.onChart i z) = z from hf₀]
    exact (F.analytic i _ hz).differentiableAt) hf.differentiableAt,
    show f (F.onChart i z) = z from hf₀, fderiv_id] at hd
  exact fun v => ⟨fderiv ℂ f (F.onChart i z) v, DFunLike.congr_fun hd v⟩

theorem rank_regular (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (h : F.regularPoint i z hz) :
    Function.Surjective (fderiv ℂ (F.onChart i) z) := by
  by_cases hc : ∃ t, collides (stableSystem hr) Q i t z
  · obtain ⟨t, ht⟩ := hc
    exact Fibre.Arc.collision_rank hr F hZ (P.pairs hY hr) i hz t ht
  let A := F.fixed i hz (𝟙 _)
  exact F.rank_kept hY hZ i hz (A.keeps_regular h (fun t he => hc ⟨t, (A.point_eq_iff t).mp he⟩))

theorem rank_regular_real (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {x : RealModel e} (hx : complexify e x ∈ (Q i).coordinates.domain)
    (h : F.regularPoint i (complexify e x) hx) :
    Function.Surjective (fderiv ℝ (F.chartMap i) x) := by
  have hs := F.rank_regular hY hZ i hx h
  have ha := ((F.analytic i _ hx).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
    (complexify e).hasFDerivAt
  have hb := (complexify d).symm.hasFDerivAt.comp x ha
  rw [chartMap, hb.fderiv]
  intro v
  obtain ⟨w, hw⟩ := hs (complexify d v)
  refine ⟨(complexify e).symm w, ?_⟩
  change (complexify d).symm (fderiv ℂ (F.onChart i) (complexify e x)
    (complexify e ((complexify e).symm w))) = v
  rw [ContinuousLinearEquiv.apply_symm_apply, hw, ContinuousLinearEquiv.symm_apply_apply]

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
