import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckParameter

/-! Simultaneous independent parameters and their actual analytic plumbing models. -/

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

open Filter Forget.Fibre StableMarkedFamilyOver
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n d : ℕ} {ι : Type} (Y : ι → StableMarkedFamilyOver k g n) (i : ι)
  [IsAffine (Y i).base] (A : LocalChart (Y i).ground d) {x : Model d}
local notation "F" => StableMarkedFamilyOver.family (Y i)
local notation "p" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y i)))

theorem modeled_parameters [LocallyOfFiniteType (Y i).ground] (hx : x ∈ A.domain)
    (hc : ∀ L : StableMarkedCurveFamily D g n, AtlasAt Y Jet.base L) :
    let I := Nodes F (A.point x)
    let U := {y | Smooth (pullback.snd p (A.point y))}
    ∃ (P : Parameters d x I U)
      (M : ∀ j : I, Sheet.ModelAt F (j.val ≫ SmoothingDensity.inc F)),
      (∀ᶠ y in 𝓝 x, y ∈ U ↔ ∀ j, P.f j y ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, ∀ j, (M j).pair.parameter (A.point y) = P.f j y := by
  let I := Nodes F (A.point x)
  let _ := finite_nodes F (A.point x)
  let _ : IsLocallyNoetherian (Y i).base := LocallyOfFiniteType.isLocallyNoetherian (Y i).ground
  choose z hz hz' hn using fun j : I => marked_node F (A.point x) j
  let hA := A.analytic x hx
  let _ := A.etale
  have test (j : I) : ∃ v : Model d, ∀ l : I,
      liftable F hA (l.val ≫ SmoothingDensity.inc F) v ↔ l ≠ j := by
    obtain ⟨t,ht,hg,hno,hu⟩ := SmoothingDensity.independent_tangent Y i (A.point x)
      (A.ground_eq hx) (z j) (hz j) (hn j) hc
    obtain ⟨v,rfl⟩ := Jet.exhaustive hA A.projection
      ((A.isOpen.eventually_mem hx).mono A.section_eq) t ht (by rw [A.base]; exact hg)
    refine ⟨v,fun l => ?_⟩
    rw [← hz']
    refine ⟨?_,?_⟩
    · rintro h rfl
      exact hno h
    · intro h
      apply hu (z l) (hz l) (hn l)
      intro e
      apply h
      apply node_injective F (Y i).ground _ (A.ground_eq hx)
      change (l.val ≫ SmoothingDensity.inc F) o = (j.val ≫ SmoothingDensity.inc F) o
      rw [← hz',← hz',Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,e]
  choose v hv using test
  choose f hf hf₀ hf' hfU hs using fun j : I =>
    modeled_parameter F hA j (v j) (fun h => ((hv j j).mp h) rfl)
  choose M hM using fun j => (hs j).2
  refine ⟨⟨f,hf,hf₀,hfU,v,fun l j => (hf' l (v j)).trans (hv j l)⟩,M,?_,eventually_all.mpr hM⟩
  filter_upwards [eventually_all.mpr hfU,punctured_smooth F hA f (fun j => (hs j).1)] with y hy hy'
  exact ⟨fun h j => hy j h,hy'⟩


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
