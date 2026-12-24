import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeAnalytic
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeTangent

/-! Local analytic equations for all nodes with pairwise independent differentials. -/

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

structure Parameters (d : ℕ) (x : Model d) (I : Type) (U : Set (Model d)) where
  f : I → Model d → ℂ
  analytic : ∀ i, AnalyticAt ℂ (f i) x
  center : ∀ i, f i x = 0
  away : ∀ i, ∀ᶠ y in 𝓝 x, y ∈ U → f i y ≠ 0
  direction : I → Model d
  diagonal : ∀ i j, fderiv ℂ (f i) x (direction j) = 0 ↔ i ≠ j

variable {g n d : ℕ} {ι : Type} (Y : ι → StableMarkedFamilyOver k g n) (i : ι)
  [IsAffine (Y i).base] (A : LocalChart (Y i).ground d) {x : Model d}
local notation "F" => StableMarkedFamilyOver.family (Y i)
local notation "p" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y i)))
local notation "X" => pullback p (A.point x)
local notation "q" => pullback.snd p (A.point x)

theorem parameters (hx : x ∈ A.domain)
    (hc : ∀ L : StableMarkedCurveFamily D g n, AtlasAt Y Jet.base L) :
    let _ := (F).prestable.lfp
    let I := {z : ↥X // z ∉ (q).smoothLocus}
    let U := {y | Smooth (pullback.snd p (A.point y))}
    Finite I ∧ Nonempty (Parameters d x I U) := by
  let _ := (F).prestable.lfp
  let I := {z : ↥X // z ∉ (q).smoothLocus}
  let G := (F).prestable.geometricFibres ℂ (A.point x)
  let _ := (F).prestable.proper
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (q)
  let _ : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace (q)
  let _ : IsNoetherian X := ⟨⟩
  refine ⟨(actualNodalCurve_nonSmooth_finite (q) G.nodal).to_subtype,?_⟩
  choose z hz hz₀ hn using fun j : I => choose_node (q) G.nodal j j.property
  let hA := A.analytic x hx
  let _ := A.etale
  have test (j : I) : ∃ v : Model d, ∀ l : I,
      liftable F hA (z l ≫ pullback.fst p (A.point x)) v ↔ l ≠ j := by
    obtain ⟨t,ht,hg,hno,hu⟩ := SmoothingDensity.independent_tangent Y i (A.point x)
      (A.ground_eq hx) (z j) (hz j) (hn j) hc
    obtain ⟨v,rfl⟩ := Jet.exhaustive hA A.projection
      ((A.isOpen.eventually_mem hx).mono A.section_eq) t ht (by rw [A.base]; exact hg)
    refine ⟨v,fun l => ⟨?_,?_⟩⟩
    · rintro h rfl
      exact hno h
    · intro h
      exact hu (z l) (hz l) (hn l) (by rw [hz₀,hz₀];exact fun e => h (Subtype.ext e))
  choose v hv using test
  choose f hf hf₀ hf' hfU using fun j : I =>
    function_of_obstruction F hA (z j ≫ pullback.fst p (A.point x))
      (by rw [Category.assoc,pullback.condition,← Category.assoc,hz,Category.id_comp])
      (v j) (fun h => ((hv j j).mp h) rfl)
  exact ⟨f,hf,hf₀,hfU,v,fun l j => (hf' l (v j)).trans (hv j l)⟩


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
