import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealDenseSmooth

/-! Smooth curves form a dense Zariski open of every smooth étale chart. -/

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

open SmoothingDensity PencilSlice

def withChart (Y : ι → Family g n) (B : Family g n) : Option ι → Family g n
  | none => B
  | some i => Y i

theorem withChart_atlas {B : Family g n} (hY : chartAtlas Y) (hB : Chart B) :
    chartAtlas (withChart Y B) := by
  intro X
  obtain ⟨M,E,he,ht⟩ := hB X
  obtain ⟨W,C,hc,hl,hs⟩ := hY X
  let V : Option ι → Scheme.{0}
    | none => M
    | some i => W i
  let D (i : Option ι) : MarkedChartSpan X.ground (withChart Y B i).ground
      X.family (withChart Y B i).family (V i) := by
    cases i with
    | none => exact E
    | some j => exact C j
  refine ⟨V,D,?_,?_,?_⟩
  · rintro (_|i)
    · exact he
    · exact hc i
  · rintro (_|i)
    · exact ht
    · exact hl i
  · intro x
    obtain ⟨i,z,hz⟩ := hs x
    exact ⟨some i,z,hz⟩

local notation "dual" => TrivSqZeroExt ℂ ℂ
local notation "red" => Spec.map (CommRingCat.ofHom
  (AlgHom.toRingHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ)))
local notation "d₀" => Spec.algebraMap ℂ (TrivSqZeroExt ℂ ℂ)

private theorem dual_noetherian : IsLocallyNoetherian (Spec (CommRingCat.of dual)) := by
  let f : dual →ₗ[ℂ] ℂ × ℂ := {
    toFun x := (x.fst,x.snd)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let _ : Module.Finite ℂ dual := Module.Finite.of_injective f
    (fun a b h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let _ : IsArtinianRing dual := IsArtinianRing.of_finite ℂ _
  infer_instance

theorem dense (hY : chartAtlas Y) (B : Family g n) (hB : Chart B) [Smooth B.ground] :
    Dense (good B.family : Set B.base) := by
  let F := B.family
  let p := F.prestable.projection
  let _ : LocallyOfFinitePresentation p := F.prestable.lfp
  apply dense_good F B.ground
  intro y hy hs
  let v := y ≫ inc F
  let s := v ≫ p
  let z : k ⟶ pullback p s := pullback.lift v (𝟙 _) (Category.id_comp _).symm
  have hv : v (IsLocalRing.closedPoint ℂ) ∉ p.smoothLocus := by
    have h : v (IsLocalRing.closedPoint ℂ) ∈ Set.range (inc F) := ⟨_, rfl⟩
    rw [inc_range] at h
    exact h
  have he : s ≫ B.ground = 𝟙 _ := by
    change y ≫ (inc F ≫ p) ≫ B.ground = 𝟙 _ at hy
    simpa only [s, v, Category.assoc] using hy
  obtain ⟨L, b, hb, hm, hn⟩ := smooth_node (cartesianStableFamily F s) z
    (pullback.lift_snd _ _ _) (nonsmooth_fibre_mark F v hv)
  have hc : AtlasAt (withChart Y B) d₀ L :=
    withChart_atlas hY hB ⟨_, dual_noetherian, d₀, L⟩
  obtain ⟨t, ht, no⟩ := transverse_test (withChart Y B) none s he z (pullback.lift_snd _ _ _)
    L b hb hm hn hc
  have ht' : red ≫ t = y ≫ projection F := ht.trans (Category.assoc _ _ _)
  obtain ⟨c, hc, hc'⟩ := dual_smooth_lift (projection F) y hs t ht'
  apply no
  refine ⟨c ≫ inc F, ?_, ?_⟩
  · rw [← Category.assoc, hc]
    exact (show z ≫ pullback.fst p s = v from pullback.lift_fst _ _ _).symm
  · rw [Category.assoc]; exact hc'

end Submersion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
