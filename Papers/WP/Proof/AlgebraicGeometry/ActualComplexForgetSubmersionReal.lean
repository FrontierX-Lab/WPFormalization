import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRealMap
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionSection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionOpen

/-! Full differential rank of the real forgetful projection over the smooth locus. -/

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

namespace Submersion

theorem full_rank {f : Model e → Model d} {g : Model d → Model e} {x : RealModel e}
    (hf : AnalyticAt ℂ f (complexify e x)) (hg : AnalyticAt ℂ g (f (complexify e x)))
    (h : g (f (complexify e x)) = complexify e x)
    (he : ∀ᶠ z in 𝓝 (f (complexify e x)), f (g z) = z) :
    Function.Surjective (fderiv ℝ ((complexify d).symm ∘ f ∘ complexify e) x) := by
  let F := (complexify d).symm ∘ f ∘ complexify e
  let G := (complexify e).symm ∘ g ∘ complexify d
  let y := F x
  have hy : complexify d y = f (complexify e x) := (complexify d).apply_symm_apply _
  have hx : G y = x := by
    simp only [G, Function.comp_apply, hy, h, ContinuousLinearEquiv.symm_apply_apply]
  have hF : DifferentiableAt ℝ F x :=
    (complexify d).symm.differentiableAt.comp x
      ((hf.restrictScalars (𝕜 := ℝ)).differentiableAt.comp x (complexify e).differentiableAt)
  have hg' : AnalyticAt ℂ g (complexify d y) := hy.symm ▸ hg
  have hG : DifferentiableAt ℝ G y :=
    (complexify e).symm.differentiableAt.comp y
      ((hg'.restrictScalars (𝕜 := ℝ)).differentiableAt.comp y (complexify d).differentiableAt)
  have hE : F ∘ G =ᶠ[𝓝 y] id := by
    rw [← hy] at he
    filter_upwards [(complexify d).continuousAt.eventually he] with z hz
    simp only [F, G, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, hz,
      ContinuousLinearEquiv.symm_apply_apply, id_eq]
  have hd := hE.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y (show DifferentiableAt ℝ F (G y) by rw [hx]; exact hF) hG,
    hx, fderiv_id] at hd
  exact fun v => ⟨fderiv ℝ G y v, DFunLike.congr_fun hd v⟩

end Submersion

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P)

theorem rank_open (hr : 2 < 2 * g + n) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) (U : (Q.family i).base.Opens)
    (h : Smooth (cartesianStableFamily (Q.family i).family U.ι).prestable.projection)
    {x : RealModel e} (hx : complexify e x ∈ (Q i).coordinates.domain)
    (hu : (Q i).coordinates.point (complexify e x) (IsLocalRing.closedPoint ℂ) ∈ U) :
    Function.Surjective (fderiv ℝ (F.chartMap i) x) := by
  let _ := reduced_piece Q i
  let D := H.obj (Q.family i)
  let L := F i
  let C := L.chart.span
  let z := complexify e x
  have hs := Submersion.smooth_open hr D C
    (Submersion.chart Q hZ i) (Submersion.chart P hY (F.onIndex i)) L.chart.etale U.ι h
  have hi : Set.range ((Q i).coordinates.point z) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hu
  let y := IsOpenImmersion.lift U.ι ((Q i).coordinates.point z) hi
  have he : L.point z ≫ C.left = y ≫ U.ι :=
    (L.left z hx).trans (IsOpenImmersion.lift_fac _ _ hi).symm
  obtain ⟨f,hf,hf₀,hf'⟩ := L.section_of_smooth hx (pullback.fst C.left U.ι)
    (pullback.lift (L.point z) y he) (pullback.lift_fst _ _ _) hs
  exact Submersion.full_rank (F.analytic i _ hx) hf hf₀ hf'

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
