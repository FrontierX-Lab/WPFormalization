import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFibreSmoothPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionFixed
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPointOpenLift

/-! The forgotten point remains in the smooth locus on a neighbourhood. -/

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

open SmoothingDensity

namespace Projection

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "p₀" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family (F.onIndex i))))

def regularPoint (z : Model e) (hz : z ∈ (Q i).coordinates.domain) : Prop :=
  SmoothAt (P.curve (F.onIndex i) (F.onChart i z)).prestable.projection
    ((F.fixed i hz (𝟙 _)).point o)

theorem regularPoint_iff {z : Model e} (hz : z ∈ (Q i).coordinates.domain) :
    letI := (P.family (F.onIndex i)).family.prestable.lfp
    F.regularPoint i z hz ↔ ((F i).point z ≫ F.position i) o ∈ (p₀).smoothLocus := by
  let _ := (P.family (F.onIndex i)).family.prestable.lfp
  have ht := F.fixed_position i hz (𝟙 _)
  change (F.fixed i hz (𝟙 _)).point ≫ 𝟙 _ ≫
    pullback.fst (p₀) ((P (F.onIndex i)).coordinates.point (F.onChart i z)) = _ at ht
  rw [Category.id_comp] at ht
  rw [← ht]
  exact Submersion.fibre_smooth_iff (P.family (F.onIndex i)).family
    ((P (F.onIndex i)).coordinates.point (F.onChart i z)) _

theorem regular_near {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (h : F.regularPoint i z hz) :
    ∀ᶠ y in 𝓝 z, ∃ hy : y ∈ (Q i).coordinates.domain, F.regularPoint i y hy := by
  let _ := (P.family (F.onIndex i)).family.prestable.lfp
  let U := F.position i ⁻¹ᵁ (p₀).smoothLocus
  have hm : Set.range ((F i).point z) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (o)]
    exact (F.regularPoint_iff i hz).mp h
  have hl : PointLimit (F i).point (𝓝 z) ((F i).point z) :=
    fun r => ((show RegularNear _ z from (F i).regular z hz).self_of_nhds r).continuousAt
  obtain ⟨b,_,hb⟩ := hl.open_lift U.ι (IsOpenImmersion.lift_fac U.ι _ hm)
  filter_upwards [hb,(Q i).coordinates.isOpen.eventually_mem hz] with y hy hw
  refine ⟨hw,(F.regularPoint_iff i hw).mpr ?_⟩
  rw [← hy]
  exact (b y o).property

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
